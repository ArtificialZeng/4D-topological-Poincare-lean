import H3R2GaugeTransport

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D.ManifoldRelativeImmersion (JFour)
open Poincare4D.WholeWhitneyCollar (Plane)
open Poincare4D.ActualNativeChartGlobalSignBridge
  (actualChartOrientationGauge actualChartOrientationGauge_unit)
open Poincare4D.Thm51Rows34.R2 (IntersectionAmbient intersectionDerivative)
open Poincare4D.H3.OriginalSheetPair
open Poincare4D.H3.OriginalMiddleEdge
open Poincare4D.H3.OriginalCorner
open Poincare4D.H3.OriginalNativeUpper
open Poincare4D.H2R5 (BlueprintCore)
open Poincare4D.H2R5PortBridge (RawMiddle)
open Poincare4D.OriginalCountableMorseDecomposition (OriginalRealization)

namespace Poincare4D.H3.OriginalNativeLens

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
    {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
    {Bc : BlueprintCore E} {T : RawMiddle Bc} {i : ℕ} {B : BSystem T i}
    {k : Fin (Bc.raw.Bhandles i).three} {j : Fin (Bc.raw.Bhandles i).two}
    {first second : SheetHit B.d B.a k j} {χd χa : NativeChart} {ud vd ua va : ℂ}
    {C : BPairCertificate B first second χd χa ud vd ua va}
    {M : IntersectionAmbient (T.N i 7)} {O : OrientedSheets M B.d B.a}

/-- The actual common ambient calibration along the original ascending
edge. This is a compatibility of smooth structures on the original level. -/
def OriginalAscendingR2Coverage (C : BPairCertificate B first second χd χa ud vd ua va)
    (M : IntersectionAmbient (T.N i 7)) : Prop :=
  letI := (T.Nsmooth i 7).charts
  ∀ t : unitInterval, Nonempty (R2OrientationPullback JFour M.charts M.into
    (B.a j (C.ascending.arc (unitInterval.symm t))))

/-- Exact factor for changing the R2 ambient coordinates at the same
original hit. The chart derivative sign is retained explicitly. -/
theorem original_hit_ambient_gauge_product {r : Bool} {e : OriginalLevelChart T i}
    (A : OriginalHitAdmission O C r e)
    (oX : letI := (T.Nsmooth i 7).charts; letI := (T.Nsmooth i 7).manifold;
      DifferentialGeometry.ManifoldOrientation JFour (T.N i 7) 4) :
    letI := (T.Nsmooth i 7).charts
    letI := (T.Nsmooth i 7).manifold
    let q := B.d k (hitAt first second r).x
    endpointRealSign (realDet A.ambientJacobian) =
      actualChartOrientationGauge oX A.smoothLevel.restriction q *
        actualChartOrientationGauge oX e q := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  let : IsManifold JFour ∞ (T.N i 7) := (T.Nsmooth i 7).manifold
  exact original_level_transition_gauge_product oX A.smoothLevel.restriction e
    (levelR2Pullback A.level A.smoothLevel).center A.center

/-- Exact calibration at the original hit. The auxiliary level chart gauge
cancels, while the two actual source-coordinate transition signs remain. -/
theorem original_hit_corner_r2_calibration {r : Bool} {G : ActualGerms C r}
    (N : ActualCorner C r G) (A : letI := (T.Nsmooth i 7).charts; OriginalHitAdmission O C r G.chart)
    (oX : letI := (T.Nsmooth i 7).charts; letI := (T.Nsmooth i 7).manifold;
      DifferentialGeometry.ManifoldOrientation JFour (T.N i 7) 4) :
    letI := (T.Nsmooth i 7).charts
    letI := (T.Nsmooth i 7).manifold
    let q := B.d k (hitAt first second r).x
    let gd := endpointRealSign (realDet (A.descJacobian χd (descEndpoint C r)))
    let ga := endpointRealSign (realDet (A.ascJacobian χa (ascEndpoint C r)))
    actualChartOrientationGauge oX (originalUpperCornerGaugeChart N.model.chart) (N.model.chart 0) =
      (actualChartOrientationGauge oX A.smoothLevel.restriction q * gd * ga) *
        O.sign k j (hitAt first second r) := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  let : IsManifold JFour ∞ (T.N i 7) := (T.Nsmooth i 7).manifold
  intro q gd ga
  have hq : cornerValue first second r = q := by cases r <;> rfl
  let e := G.chart
  let g := actualChartOrientationGauge oX (originalUpperCornerGaugeChart N.model.chart)
  let sgn := endpointRealSign (realDet N.model.derivative.toContinuousLinearMap)
  have hc : g q = actualChartOrientationGauge oX e q * sgn :=
    (congrArg g hq).symm.trans
      ((original_corner_endpoint_gauge oX N.model).trans
        (congrArg (fun x => actualChartOrientationGauge oX e x * sgn) hq))
  -- The corner branch and the original ordered intersection use the same
  -- chartwise determinant, with the three literal coordinate changes.
  let p := hitAt first second r
  let detI := realDet (intersectionDerivative (O.D k) (O.A j) p.x p.y)
  have hI : endpointRealSign detI = O.sign k j p :=
    endpointRealSign_eq_detSign (O.transverse k j p).determinant_ne
  have ha := original_hit_ambient_gauge_product A oX
  dsimp only at ha
  have hd : endpointRealSign (Complex.normSq (velocity C.descending.curve r)) = 1 := by
    simp [endpointRealSign,sign_pos (Complex.normSq_pos.mpr N.descSource.velocity_ne)]
  have hu : endpointRealSign (Complex.normSq (velocity C.ascending.curve (!r))) = 1 := by
    simp [endpointRealSign,sign_pos (Complex.normSq_pos.mpr N.ascSource.velocity_ne)]
  have ht : endpointRealSign (realDet N.model.derivative.toContinuousLinearMap) =
      O.sign k j p *
        (actualChartOrientationGauge oX A.smoothLevel.restriction q *
          actualChartOrientationGauge oX G.chart q) * gd * ga := by
    rw [N.oriented_determinant A]
    simp only [endpoint_real_sign_mul,hd,hu,mul_one]
    change endpointRealSign detI * endpointRealSign (realDet A.ambientJacobian) * gd * ga = _
    rw [hI,ha]
  change g (N.model.chart 0) = _
  rw [show N.model.chart 0 = q from N.model.center.trans hq,hc]
  change actualChartOrientationGauge oX G.chart q *
    endpointRealSign (realDet N.model.derivative.toContinuousLinearMap) = _
  rw [ht]
  rcases actualChartOrientationGauge_unit oX G.chart q A.center with h | h <;> rw [h] <;> ring

/-- The exact underlying ascending arc traverses the original hits in
lower-edge order. Both endpoint charts stay the supplied literal charts. -/
theorem original_r2_calibration_gauge_at_hits
    {e₀ e₁ : OriginalLevelChart T i}
    (A₀ : OriginalHitAdmission O C false e₀) (A₁ : OriginalHitAdmission O C true e₁)
    (oX : letI := (T.Nsmooth i 7).charts; letI := (T.Nsmooth i 7).manifold;
      DifferentialGeometry.ManifoldOrientation JFour (T.N i 7) 4)
    (hCover : OriginalAscendingR2Coverage C M) :
    letI := (T.Nsmooth i 7).charts
    letI := (T.Nsmooth i 7).manifold
    actualChartOrientationGauge oX A₀.smoothLevel.restriction (B.d k first.x) =
      actualChartOrientationGauge oX A₁.smoothLevel.restriction (B.d k second.x) := by
  classical
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  let : IsManifold JFour ∞ (T.N i 7) := (T.Nsmooth i 7).manifold
  let γ : unitInterval → T.N i 7 := fun t => B.a j (C.ascending.arc (unitInterval.symm t))
  have hγ : Continuous γ :=
    (B.a j).continuous.comp (C.ascending.arc.continuous.comp unitInterval.continuous_symm)
  have h₀ : γ 0 = B.d k first.x := by
    change B.a j (C.ascending.arc (unitInterval.symm 0)) = _
    rw [unitInterval.symm_zero,C.ascending.finish]
    exact first.equal.symm
  have h₁ : γ 1 = B.d k second.x := by
    change B.a j (C.ascending.arc (unitInterval.symm 1)) = _
    rw [unitInterval.symm_one,C.ascending.start]
    exact second.equal.symm
  let F (t : unitInterval) := Classical.choice (hCover t)
  have hK₀ : γ 0 = B.d k (hitAt first second false).x := h₀
  have hK₁ : γ 1 = B.d k (hitAt first second true).x := h₁
  let D₀ := levelR2Pullback A₀.level A₀.smoothLevel
  let D₁ := levelR2Pullback A₁.level A₁.smoothLevel
  let hC₀ : R2OrientationPullback JFour M.charts M.into (γ 0) :=
    ⟨D₀.chart, h₀.symm ▸ D₀.center,
      (by simpa only [hK₀] using D₀.mapped), (by simpa only [hK₀] using D₀.read)⟩
  let hC₁ : R2OrientationPullback JFour M.charts M.into (γ 1) :=
    ⟨D₁.chart, h₁.symm ▸ D₁.center,
      (by simpa only [hK₁] using D₁.mapped), (by simpa only [hK₁] using D₁.read)⟩
  have h := original_r2_pullback_gauge_transport oX γ hγ F 0 1 hC₀ hC₁
  change actualChartOrientationGauge oX D₀.chart (γ 0) =
      actualChartOrientationGauge oX D₁.chart (γ 1) at h
  rw [h₀,h₁] at h
  exact h

/-- Input conversion for the existing paired upper-seam consumer. Only
actual cover and sign-convention inputs of the R2 comparison are used. -/
theorem original_endpoint_gauges_common_factor
    {G₀ : ActualGerms C false} {G₁ : ActualGerms C true}
    (N₀ : ActualCorner C false G₀) (N₁ : ActualCorner C true G₁)
    (A₀ : letI := (T.Nsmooth i 7).charts; OriginalHitAdmission O C false G₀.chart)
    (A₁ : letI := (T.Nsmooth i 7).charts; OriginalHitAdmission O C true G₁.chart)
    (oX : letI := (T.Nsmooth i 7).charts; letI := (T.Nsmooth i 7).manifold;
      DifferentialGeometry.ManifoldOrientation JFour (T.N i 7) 4)
    (hCover : OriginalAscendingR2Coverage C M)
    (hLabels : B.signs = O.signed)
    (hSourceSigns : letI := (T.Nsmooth i 7).charts;
      endpointRealSign (realDet (A₀.descJacobian χd (descEndpoint C false))) *
      endpointRealSign (realDet (A₀.ascJacobian χa (ascEndpoint C false))) =
      endpointRealSign (realDet (A₁.descJacobian χd (descEndpoint C true))) *
      endpointRealSign (realDet (A₁.ascJacobian χa (ascEndpoint C true)))) :
    letI := (T.Nsmooth i 7).charts
    letI := (T.Nsmooth i 7).manifold
    ∃ κ : ℤ,
      actualChartOrientationGauge oX (originalUpperCornerGaugeChart N₀.model.chart)
          (N₀.model.chart 0) = κ * B.signs.sign k j first ∧
      actualChartOrientationGauge oX (originalUpperCornerGaugeChart N₁.model.chart)
          (N₁.model.chart 0) = κ * B.signs.sign k j second := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  let : IsManifold JFour ∞ (T.N i 7) := (T.Nsmooth i 7).manifold
  have h := original_r2_calibration_gauge_at_hits A₀ A₁ oX hCover
  have h₀ := original_hit_corner_r2_calibration N₀ A₀ oX
  have h₁ := original_hit_corner_r2_calibration N₁ A₁ oX
  dsimp only at h h₀ h₁
  change _ = ((actualChartOrientationGauge oX A₀.smoothLevel.restriction (B.d k first.x) * _) * _) *
    O.sign k j first at h₀
  change _ = ((actualChartOrientationGauge oX A₁.smoothLevel.restriction (B.d k second.x) * _) * _) *
    O.sign k j second at h₁
  let κ := actualChartOrientationGauge oX A₀.smoothLevel.restriction (B.d k first.x) *
      (endpointRealSign (realDet (A₀.descJacobian χd (descEndpoint C false))) *
        endpointRealSign (realDet (A₀.ascJacobian χa (ascEndpoint C false))))
  have hL₀ : B.signs.sign k j first = O.sign k j first :=
    congrArg (fun signs => signs.sign k j first) hLabels
  have hL₁ : B.signs.sign k j second = O.sign k j second :=
    congrArg (fun signs => signs.sign k j second) hLabels
  refine ⟨κ,?_,?_⟩
  · rw [h₀,hL₀]
    dsimp [κ]
    ring
  · rw [h₁,hL₁]
    dsimp [κ]
    rw [h,hSourceSigns]
    ring

end Poincare4D.H3.OriginalNativeLens
