import EndpointSignTransport

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualEndpointWhitneyDeterminants
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open ActualTransverseSphereCornerChart PrescribedCornerNormalFrame
open OpenEqOnWhitneyCollar ActualOpenEdgeWhitney ActualCornerCollarGerms
open ActualLowerWhitneyRepresentative ActualOneCornerLowerCoefficient
open ActualZeroCornerLowerDeterminant ActualZeroCornerSignConstancy
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}


/-- Positive comparison in an actual one-dimensional quotient reduces to
the scalar coefficient, with the nonzero corner class retained. -/
theorem positive_smul_comparison_iff {M : Type*} [AddCommGroup M] [Module ℝ M]
    {x y : M} {c σ : ℝ} (hy : y ≠ 0) (he : x=c • y) :
    (∃ d : ℝ, 0<d ∧ σ • x=d • y) ↔ 0<σ*c := by
  rw [he,smul_smul]
  constructor
  · rintro ⟨d,hd,heq⟩
    have hh : σ*c=d := (smul_left_injective ℝ hy) heq
    rwa [hh]
  · intro hh
    exact ⟨σ*c,hh,rfl⟩

theorem zero_positive_comparison_iff_delta
    {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
    (W : OpenWholeCollar O T Q S a b E) (σ t : ℝ)
    (ht : t ∈ Ioo (0:ℝ) 1) (hs : t < E.edges.F.width/8) :
    (∃ c : ℝ, 0<c ∧ σ • canonicalLowerClass W t ht = c • zeroCornerLowerClass W t ht hs) ↔
    0 < σ * endpointDelta E t := by
  obtain ⟨hden,c,hc,_⟩ := zeroCornerDeterminantTarget_holds O T Q S a b A γL γR E W t ht hs
  have hv : zeroCornerLowerClass W t ht hs ≠ 0 :=
    actual_whole_zero_lower_corner_class O T Q S a b A E W ht hs
  apply (positive_smul_comparison_iff (σ:=σ) hv hc.2.1).trans
  have hroom : t ∈ Ico 0 (endpointRoom E) := ⟨ht.1.le,lt_min ht.2 hs⟩
  have hd := (eq_div_iff hden.ne').mp hc.2.2.1
  have hd' : c * normalDet
      (firstCoordinateVelocity O T Q S a b E.edges.F.C₀.chart A.arcs.leftExtension t)
      (normalQuarterTurn (firstCoordinateVelocity O T Q S a b E.edges.F.C₀.chart A.arcs.leftExtension t)) =
      endpointDelta E t := hd.trans (endpointDelta_zero_reading E hroom).symm
  rw [←hd',←mul_assoc,mul_pos_iff_of_pos_right hden]

theorem one_positive_comparison_iff_delta
    {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
    (W : OpenWholeCollar O T Q S a b E) (σ t : ℝ)
    (ht : t ∈ Ioo (0:ℝ) 1) (hs : 1-t < E.edges.F.width/8) :
    (∃ c : ℝ, 0<c ∧ σ • canonicalLowerClass W t ht = c • oneCornerLowerClass W t ht hs) ↔
    σ * endpointDelta E t < 0 := by
  have hc := actual_one_corner_determinant_ratio_comparison W t ht hs
  have hv : oneCornerLowerClass W t ht hs ≠ 0 := by
    intro hz
    apply canonical_lower_class_ne_zero W t ht
    rw [hc.2,hz,smul_zero]
  rw [positive_smul_comparison_iff hv hc.2]
  have hden := normal_quarter_turn_det_pos (actual_one_corner_velocity_ne_zero E t ht hs)
  have hd : oneCornerDeterminantRatio E t *
      normalDet (oneCornerVelocity E t) (normalQuarterTurn (oneCornerVelocity E t)) =
      normalDet (oneCornerVelocity E t) (canonicalSecondNormalReading E t) := by
    unfold oneCornerDeterminantRatio
    exact div_mul_cancel₀ _ hden.ne'
  have hh : (σ * oneCornerDeterminantRatio E t) *
      normalDet (oneCornerVelocity E t) (normalQuarterTurn (oneCornerVelocity E t)) =
      -(σ * endpointDelta E t) := by
    rw [mul_assoc,hd,endpointDelta_one_reading E ht hs]
    ring
  rw [←mul_pos_iff_of_pos_right hden,hh,neg_pos]

/-- Exact multiplication sign transport from the proved endpoint products. -/
theorem signed_positive_iff_of_product_pos {x y σ : ℝ} (h : 0<x*y) :
    (0<σ*x ↔ 0<σ*y) := by
  rcases mul_pos_iff.mp h with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · simp only [mul_pos_iff,hx,hy,not_lt_of_ge hx.le,not_lt_of_ge hy.le,
      and_true,and_false,or_false]
  · simp only [mul_pos_iff,hx,hy,not_lt_of_ge hx.le,not_lt_of_ge hy.le,
      and_true,and_false,false_or]

theorem signed_negative_iff_of_product_pos {x y σ : ℝ} (h : 0<x*y) :
    (σ*x<0 ↔ σ*y<0) := by
  simpa only [neg_mul,neg_pos] using (signed_positive_iff_of_product_pos (σ := -σ) h)

/-- Both actual quotient equations can use the SAME sign precisely when
that sign is positive at ZERO and negative at ONE in the forward convention. -/
theorem singleSignPositiveCorners_iff_endpoint_signs
    {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
    (W : OpenWholeCollar O T Q S a b E) :
    SingleSignPositiveCorners W ↔
      ∃ σ : ℝ, (σ=1 ∨ σ= -1) ∧ 0<σ*endpointDelta E 0 ∧ σ*endpointDelta E 1<0 := by
  have hη := endpointRoom_pos E
  have hη1 : endpointRoom E ≤ 1 := min_le_left _ _
  have hη8 : endpointRoom E ≤ E.edges.F.width/8 := min_le_right _ _
  have hprod := actual_endpoint_sign_products W
  constructor
  · rintro ⟨σ,hσ,hzero,hone⟩
    have htz : endpointRoom E/2 ∈ Ioo (0:ℝ) 1 := by constructor <;> linarith
    have hsz : endpointRoom E/2 < E.edges.F.width/8 := by linarith
    have hto : 1-endpointRoom E/2 ∈ Ioo (0:ℝ) 1 := by constructor <;> linarith
    have hso : 1-(1-endpointRoom E/2) < E.edges.F.width/8 := by linarith
    have hz := (zero_positive_comparison_iff_delta W σ _ htz hsz).mp (hzero _ htz hsz)
    have ho := (one_positive_comparison_iff_delta W σ _ hto hso).mp (hone _ hto hso)
    refine ⟨σ,hσ,?_,?_⟩
    · exact (signed_positive_iff_of_product_pos
        (hprod.1 _ ⟨htz.1.le,by linarith⟩)).mp hz
    · exact (signed_negative_iff_of_product_pos
        (hprod.2 _ ⟨by linarith,hto.2.le⟩)).mp ho
  · rintro ⟨σ,hσ,hzero,hone⟩
    refine ⟨σ,hσ,?_,?_⟩
    · intro t ht hs
      apply (zero_positive_comparison_iff_delta W σ t ht hs).mpr
      exact (signed_positive_iff_of_product_pos
        (hprod.1 t ⟨ht.1.le,lt_min ht.2 hs⟩)).mpr hzero
    · intro t ht hs
      apply (one_positive_comparison_iff_delta W σ t ht hs).mpr
      have hroom : t ∈ Ioc (1-endpointRoom E) 1 := by
        constructor
        · have : 1-t < endpointRoom E := lt_min (by linarith [ht.1]) hs
          linarith
        · exact ht.2.le
      exact (signed_negative_iff_of_product_pos (hprod.2 t hroom)).mpr hone

theorem single_sign_scalar_iff {x y : ℝ} :
    (∃ σ : ℝ, (σ=1 ∨ σ= -1) ∧ 0<σ*x ∧ σ*y<0) ↔ x*y<0 := by
  constructor
  · rintro ⟨σ,hσ,hx,hy⟩
    rcases hσ with rfl | rfl
    · simp only [one_mul] at hx hy
      exact mul_neg_of_pos_of_neg hx hy
    · simp only [neg_one_mul] at hx hy
      exact mul_neg_of_neg_of_pos (neg_pos.mp hx) (neg_lt_zero.mp hy)
  · intro h
    rcases mul_neg_iff.mp h with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact ⟨1,Or.inl rfl,by simpa,by simpa⟩
    · exact ⟨-1,Or.inr rfl,by simpa,by simpa⟩

theorem actual_single_sign_iff_opposite_endpoint_determinants
    {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
    (W : OpenWholeCollar O T Q S a b E) :
    SingleSignPositiveCorners W ↔ endpointDelta E 0 * endpointDelta E 1 < 0 :=
  (singleSignPositiveCorners_iff_endpoint_signs W).trans single_sign_scalar_iff

end Poincare4D.ActualEndpointWhitneyDeterminants
#print axioms Poincare4D.ActualEndpointWhitneyDeterminants.actual_single_sign_iff_opposite_endpoint_determinants
