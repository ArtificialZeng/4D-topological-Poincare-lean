import B2CProductBornStateR3b
import B2CAlignedMorseChartR3b

noncomputable section
set_option autoImplicit false
open Set Filter Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff Topology
namespace Poincare4D.B2S
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
private local instance : IsManifold fiveModel ∞ ProductNativeR3b := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ ProductNativeR3b
  infer_instance

namespace B2CProductBornStateR3b

abbrev r (B : B2CProductBornStateR3b) : ℝ := B.birth.localBirth.r

theorem r_pos (B : B2CProductBornStateR3b) : 0 < B.r := B.birth.localBirth.positive

abbrev d (B : B2CProductBornStateR3b) : ℝ := B.R / 4

theorem d_pos (B : B2CProductBornStateR3b) : 0 < B.d := div_pos B.positive_R (by norm_num)

theorem width_square (B : B2CProductBornStateR3b) : 4 * B.r^3 < B.d^2 := by
  change 4 * B.r^3 < (B.R / 4)^2
  nlinarith only [B.transverse_margin,B.r_pos]

def box (B : B2CProductBornStateR3b) : Set E5 :=
  literalCoordinates ⁻¹' (Icc (-2*B.r) (2*B.r) ×ˢ closedBall (0 : BirthTrans) B.d)

def openBox (B : B2CProductBornStateR3b) : Set E5 :=
  literalCoordinates ⁻¹' (Ioo (-2*B.r) (2*B.r) ×ˢ ball (0 : BirthTrans) B.d)

theorem openBox_open (B : B2CProductBornStateR3b) : IsOpen B.openBox :=
  (isOpen_Ioo.prod isOpen_ball).preimage literalCoordinates.continuous

theorem openBox_sub (B : B2CProductBornStateR3b) : B.openBox ⊆ B.box :=
  preimage_mono (prod_mono Ioo_subset_Icc_self ball_subset_closedBall)

theorem box_compact (B : B2CProductBornStateR3b) : IsCompact B.box := by
  change IsCompact (literalCoordinates ⁻¹' _)
  exact literalCoordinates.toHomeomorph.isCompact_preimage.mpr
    (isCompact_Icc.prod (isCompact_closedBall _ _))

theorem center_in (B : B2CProductBornStateR3b) {t : ℝ}
    (ht : t ∈ Icc (-B.r) B.r) : axis t ∈ B.openBox := by
  change literalCoordinates (axis t) ∈ Ioo _ _ ×ˢ ball _ _
  rw [literalCoordinates_axis]
  exact ⟨⟨by linarith [B.r_pos,ht.1],by linarith [B.r_pos,ht.2]⟩,mem_ball_self B.d_pos⟩

theorem box_in_core (B : B2CProductBornStateR3b) :
    B.box ⊆ literalCoordinates ⁻¹' (Ioo (-B.l) B.l ×ˢ ball (0 : BirthTrans) B.R) := by
  intro x hx
  change literalCoordinates x ∈ Icc _ _ ×ˢ closedBall _ _ at hx
  exact ⟨⟨by linarith [hx.1.1,B.axial_margin,B.r_pos],
      by linarith [hx.1.2,B.axial_margin,B.r_pos]⟩,
    closedBall_subset_ball (show B.R/4 < B.R by linarith [B.positive_R]) hx.2⟩

theorem box_source (B : B2CProductBornStateR3b) : B.box ⊆ B.e.source :=
  B.box_in_core.trans (B.core_in.trans B.birth.ball_source)

theorem box_height (B : B2CProductBornStateR3b) {y : E5} (hy : y ∈ B.box) :
    B.T.val.f (B.e y) = 1/2 + Poincare4D.B2S.birth (3*B.r^2) y :=
  B.born_core_height (B.box_in_core hy)

def e5 (B : B2CProductBornStateR3b) :
    PartialDiffeomorph 𝓘(ℝ,E5) fiveModel E5 ProductNativeR3b ∞ :=
  B.e.trans (modelChange productCapR2).toPartialDiffeomorph

theorem box_source5 (B : B2CProductBornStateR3b) : B.box ⊆ B.e5.source :=
  fun _ hy => ⟨B.box_source hy,mem_univ _⟩

def patch (B : B2CProductBornStateR3b) (upper : Bool) : Set E5 :=
  B.openBox ∩ (fun y : E5 => y 0) ⁻¹' (if upper then Iio 0 else Ioi 0)

theorem patch_open (B : B2CProductBornStateR3b) (upper : Bool) : IsOpen (B.patch upper) := by
  have h : IsOpen (if upper then Iio (0:ℝ) else Ioi 0) := by cases upper <;> simp [isOpen_Iio,isOpen_Ioi]
  exact B.openBox_open.inter (h.preimage (continuous_apply 0))

theorem patch_disjoint (B : B2CProductBornStateR3b) : Disjoint (B.patch false) (B.patch true) :=
  Set.disjoint_left.mpr fun x h h' =>
    (not_lt_of_ge (show 0 < x 0 from h.2).le) (show x 0 < 0 from h'.2)

theorem center_in_patch (B : B2CProductBornStateR3b) (upper : Bool) :
    axis (birthCenterR3b B.r upper) ∈ B.patch upper := by
  have hr := B.r_pos
  cases upper
  · refine ⟨B.center_in ⟨by simp [birthCenterR3b]; linarith,by simp [birthCenterR3b]⟩,?_⟩
    simpa [birthCenterR3b,axis] using hr
  · refine ⟨B.center_in ⟨by simp [birthCenterR3b],by simp [birthCenterR3b]; linarith⟩,?_⟩
    simpa [birthCenterR3b,axis] using hr

/-- The actual normal chart in each half of the product birth box. -/
theorem exists_box_chart (B : B2CProductBornStateR3b) (upper : Bool) :
    ∃ (d : MorseNormalChart fiveModel B.T.val.f (B.e (axis (birthCenterR3b B.r upper))))
      (n : PartialDiffeomorph 𝓘(ℝ,E5) 𝓘(ℝ,E5) E5 E5 ∞),
      d.χ = (n.symm.trans B.e5).toOpenPartialHomeomorph ∧
      n.source ⊆ B.patch upper ∧
      (n : E5 → E5) = birthNormalCoordR3b B.r upper ∧
      (∀ y ∈ n.source, |y 0 - birthCenterR3b B.r upper| < B.r) ∧
      d.k = birthMorseIndexR3b upper ∧ 8*d.r₀ < d.R ∧
      d.χ '' ball 0 d.R' ⊆ B.e '' B.patch upper := by
  apply exists_aligned_morse_chartR3b B.e5 B.r_pos upper (1/2) (B.patch upper)
      (B.patch_open upper) (fun _ hy => B.box_source5 (B.openBox_sub hy.1))
      (B.center_in_patch upper) (fun _ hy => B.box_height (B.openBox_sub hy.1))
  let y := axis (birthCenterR3b B.r upper)
  have hy := B.openBox_sub (B.center_in_patch upper).1
  have hInt := B.band_nativeInterior (Ioo_subset_Icc_self
    (show B.T.val.f (B.e y) ∈ Ioo productBirthOuterA productBirthOuterB by
      rw [B.height]
      exact B.birth.new_band y (B.core_in (B.box_in_core hy))))
  have hc : IsCriticalPointAt nativeModel B.T.val.f (B.e y) := by
    have hh : B.e y ∈ Crit B.T.val := by
      rw [B.critical]
      cases upper <;> simp [y,birthCenterR3b,p,q]
    exact hh.2
  change morseIndex fiveModel B.T.val.f (B.e y) = _
  have heq : morseIndex fiveModel B.T.val.f (B.e y) =
      morseIndex nativeModel B.T.val.f (B.e y) :=
    DifferentialGeometry.Morse.sigNeg_chartHessianAt_transContinuousLinearEquiv
      nativeModel fiveCoordinates B.T.val.smooth hInt hc
  refine heq.trans ?_
  cases upper
  · exact B.p_index
  · exact B.q_index

end B2CProductBornStateR3b

end Poincare4D.B2S
