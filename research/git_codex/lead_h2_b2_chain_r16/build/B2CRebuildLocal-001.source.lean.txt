import B2CCollarRegularR2
import B2CNativeSwapAdapter

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ (W U)
  infer_instance

/-- A normalized chart with its entire working image in the selected room.
The closed sup-norm model core is inside the region of model descent. -/
structure B2CRebuildModel (g : W U → ℝ) (p : W U) (O : Set (W U)) where
  chart : MorseNormalChart fiveModel g p
  in_room : chart.χ '' ball 0 chart.R' ⊆ O
  small_core : ∀ y ∈ closedBall (0 : E5) chart.r₀, morseNorm 5 y < chart.R / 2

omit [T2Space P] in
theorem exists_rebuild_model {g : W U → ℝ} (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    {p : W U} (hp : nativeModel.IsInteriorPoint p)
    (hnd : IsNondegenerateCriticalPointAt nativeModel g p)
    {O : Set (W U)} (hO : IsOpen O) (hpO : p ∈ O) : Nonempty (B2CRebuildModel g p O) := by
  have hg₅ : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g :=
    fiveCoordinates.contMDiff_transContinuousLinearEquiv_left.mpr hg
  have hp₅ : fiveModel.IsInteriorPoint p :=
    (((modelChange U).isLocalDiffeomorph p).isInteriorPoint_iff (by simp)).mp hp
  have hnd₅ : IsNondegenerateCriticalPointAt fiveModel g p :=
    (DifferentialGeometry.Morse.isNondegenerateCriticalPointAt_transContinuousLinearEquiv_iff
      nativeModel fiveCoordinates hg hp).mpr hnd
  obtain ⟨c,hc,_,_,hcout,_,_⟩ := exists_morse_chart_in fiveModel hg₅ p hp₅
    (morseIndex fiveModel g p) (morseIndex_le p) hnd₅ rfl O hO hpO
  obtain ⟨d,hχ,_,_,_⟩ := exists_normal_chart_of_handle_chart c hc rfl 1 zero_lt_one
  obtain ⟨s,hs,hsub⟩ := Metric.isOpen_iff.mp (isOpen_morseNorm_lt (n := 5) (d.R / 2))
    0 (by simpa only [mem_ofPred_eq, morseNorm_zero] using half_pos d.R_pos)
  let r := min (s/2) (d.R/16)
  have hr : 0 < r := lt_min (half_pos hs) (div_pos d.R_pos (by norm_num))
  have hrR : 4*r < d.R := by
    have h : r ≤ d.R/16 := min_le_right _ _
    linarith [d.R_pos]
  let d' : MorseNormalChart fiveModel g p := {d with r₀ := r, hr₀ := hr, hr₀R := hrR}
  refine ⟨⟨d', ?_, ?_⟩⟩
  · rintro _ ⟨y,hy,rfl⟩
    apply hcout
    change d.χ y ∈ c.χ.target
    rw [← hχ]
    exact d.χ.map_source (d.hball hy)
  · intro y hy
    apply hsub
    rw [mem_ball]
    have hy' : dist y 0 ≤ r := hy
    exact hy'.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hs))

namespace B2CRebuildModel

variable {g : W U → ℝ} {p : W U} {O : Set (W U)} (A : B2CRebuildModel g p O)

def core : Set (W U) := A.chart.χ '' closedBall (0 : E5) A.chart.r₀
def modelRoom : Set (W U) := A.chart.χ '' {y | morseNorm 5 y < A.chart.R / 2}

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
theorem core_compact : IsCompact A.core := by
  apply (isCompact_closedBall _ _).image_of_continuousOn
  exact A.chart.χ.continuousOn.mono fun x hx =>
    A.chart.hball (closedBall_subset_ball (by linarith [A.chart.hr₀,A.chart.hr₀R,A.chart.hRR']) hx)

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
theorem center_in_core : p ∈ A.core :=
  ⟨0, mem_closedBall_self A.chart.hr₀.le, A.chart.hχ0⟩

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
theorem core_in_modelRoom : A.core ⊆ A.modelRoom := image_mono A.small_core

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
theorem modelRoom_open : IsOpen A.modelRoom :=
  A.chart.isOpen_image_of_lt (by linarith [A.chart.R_pos,A.chart.hRR'])

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
theorem modelRoom_in : A.modelRoom ⊆ O := by
  refine (image_mono ?_).trans A.in_room
  intro y hy
  exact A.chart.mem_ball_of_le (by linarith [show morseNorm 5 y < A.chart.R / 2 from hy,
    A.chart.R_pos])

def field (x : W U) : TangentSpace fiveModel x :=
  A.chart.push A.chart.modelY x

theorem field_smooth : ContMDiff fiveModel fiveModel.tangent ∞
    (fun x => (⟨x,A.field x⟩ : TangentBundle fiveModel (W U))) :=
  A.chart.contMDiff_push_modelY

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
theorem field_descent (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {x : W U} (hx : x ∈ A.modelRoom) (hc : ¬ IsCriticalPointAt nativeModel g x)
    (hp : IsCriticalPointAt nativeModel g p) : dfV fiveModel g A.field x < 0 := by
  obtain ⟨y,hy,rfl⟩ := hx
  exact A.chart.dfV_push_modelY_neg hg (by linarith [show morseNorm 5 y < A.chart.R / 2 from hy,
    A.chart.R_pos]) (fun he => hc (by rwa [he,A.chart.hχ0]))

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
theorem model_exact {y : E5} (hy : ‖y‖ < A.chart.r₀) :
    mfderiv fiveModel 𝓘(ℝ,E5) A.chart.χ.symm (A.chart.χ y) (A.field (A.chart.χ y)) =
      ModelField.modelField A.chart.k A.chart.r₀ y := by
  apply A.chart.pullback_push_modelY
  have hs := A.small_core y (by rw [mem_closedBall, dist_zero_right]; exact hy.le)
  linarith [A.chart.R_pos]

end B2CRebuildModel

/-- Pull the accepted regular interior field back along the zero parameter
slice and use the genuine five-coordinate field transport. -/
theorem exists_local_rebuild_descent {g : W U → ℝ}
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    {x : W U} (hx : nativeModel.IsInteriorPoint x)
    (hc : ¬ IsCriticalPointAt nativeModel g x) :
    ∃ (O : Set (W U)) (V : (y : W U) → TangentSpace fiveModel y),
      IsOpen O ∧ x ∈ O ∧ ContMDiffOn fiveModel fiveModel.tangent ∞
        (fun y => (⟨y,V y⟩ : TangentBundle fiveModel (W U))) O ∧
      ∀ y ∈ O, dfV fiveModel g V y < 0 := by
  let H : W U × ℝ → ℝ := fun z => g z.1
  let j : W U → W U × ℝ := fun z => (z,0)
  obtain ⟨R,hxR,hR,V,hV,hRate,_⟩ :=
    Poincare4D.ActualGlobalSpatialFamilyField.interior_local_spatial_field U H
      (hg.comp contMDiff_fst) (x,0) hx hc
  let O := j ⁻¹' R
  let F : (y : W U) → TangentSpace nativeModel y := fun y => V (j y)
  have hj : ContMDiff nativeModel (nativeModel.prod 𝓘(ℝ,ℝ)) ∞ j :=
    contMDiff_id.prodMk contMDiff_const
  have hs : ContMDiffOn nativeModel nativeModel.tangent ∞
      (fun y => (⟨y,F y⟩ : TangentBundle nativeModel (W U))) O :=
    hV.comp hj.contMDiffOn (fun _ hy => hy)
  have htan : ContMDiffOn nativeModel fiveModel.tangent ∞
      (fun y => (⟨y,toFiveField F y⟩ : TangentBundle fiveModel (W U))) O :=
    ((modelChange U).contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp_contMDiffOn hs
  refine ⟨O,toFiveField F,hR.preimage hj.continuous,hxR,?_,?_⟩
  · exact (fiveCoordinates.contMDiffOn_transContinuousLinearEquiv_left (I := nativeModel)).mpr htan
  · intro y hy
    rw [toFiveField_rate g hg F y]
    change LT.lt (α := ℝ) (mfderiv nativeModel 𝓘(ℝ,ℝ) g y (F y)) 0
    have hyR : (mfderiv nativeModel 𝓘(ℝ,ℝ) g y (F y) : ℝ) = -1 := hRate (j y) hy
    rw [hyR]
    exact neg_lt_zero.mpr (zero_lt_one : (0 : ℝ) < 1)

end Poincare4D.B2S
