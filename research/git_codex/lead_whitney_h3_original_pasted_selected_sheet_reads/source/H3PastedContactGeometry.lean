import H3NativeLensLowerEdgeJet
import NativeWhitneyLensSeamCoordinatesCore
import NativeWhitneyCornerEdgeEqOnCore

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)
open Poincare4D.ManifoldRelativeImmersion (JFour)
open Poincare4D.WholeWhitneyCollar
open Poincare4D.PrescribedLocalCornerPatch (openSquare)
open Poincare4D.ActualNativeWhitneyOriginalPairCollar (originalPairCornerMap)
open Poincare4D.ActualNativeWhitneyOriginalPairCollarJets
open Poincare4D.ActualNativeWhitneyLensSeamCoordinates
open Poincare4D.ActualNativeWhitneySmoothInwardGerm (nativeStripCoords)
open Poincare4D.ActualNativeWhitneyCompleteEdgeStrip (edgeBand)
open Poincare4D.ActualNativeWhitneyCollarPaste
open Poincare4D.ActualNativeWhitneyCornerEdgeEqOn (nativeCornerEdgeRead)

namespace Poincare4D.H3.OriginalNativeLens

/-- The precise selected-sheet incidences in physical lens coordinates. -/
def LensSheetRead {X : Type} (D A : Set X) (x : X) (z : Plane) : Prop :=
  (x ∈ D ↔ z.2 = 0) ∧ (x ∈ A ↔ z.2 = z.1 * (1-z.1))

private theorem source_corner_formula (rev : Bool) (p : Plane) :
    seamCornerSource rev p =
      (seamTime rev (p.1+p.2), p.2 * (1-(p.1+p.2))) := by
  cases rev <;> apply Prod.ext <;>
    simp only [seamCornerSource, cornerSourceOne, cornerSourceZero, seamTime,
      Bool.false_eq_true, ite_false, ite_true] <;> ring

private theorem corner_chart_formula (rev : Bool) {r : ℝ} (hr : r ≤ 1/8)
    {p : Plane} (hp : p ∈ ball (0 : ℝ) r ×ˢ ball (0 : ℝ) r) :
    seamCornerHomeo rev p = seamCornerSource rev p := by
  have h₁ : |p.1| < r := by simpa [mem_ball, Real.dist_eq] using hp.1
  have h₂ : |p.2| < r := by simpa [mem_ball, Real.dist_eq] using hp.2
  have h₁' := abs_lt.mp h₁
  have h₂' := abs_lt.mp h₂
  have hr' : 0 < r := (abs_nonneg _).trans_lt h₁
  have hW : p ∈ openSquare r := by
    change (-2*r < p.1 ∧ p.1 < 2*r) ∧ (-2*r < p.2 ∧ p.2 < 2*r)
    exact ⟨⟨by linarith [h₁'.1], by linarith [h₁'.2]⟩,
      ⟨by linarith [h₂'.1], by linarith [h₂'.2]⟩⟩
  cases rev
  · exact sourceCornerHomeoZero_eq hr hW
  · exact sourceCornerHomeoOne_eq hr hW

private theorem corner_lens_axes (rev : Bool) {r : ℝ} (hr : r ≤ 1/8)
    {p : Plane} (hp : p ∈ ball (0 : ℝ) r ×ˢ ball (0 : ℝ) r) :
    let z := seamCornerHomeo rev p
    (z.2 = 0 ↔ p.2 = 0) ∧ (z.2 = z.1*(1-z.1) ↔ p.1 = 0) := by
  dsimp only
  rw [corner_chart_formula rev hr hp, source_corner_formula]
  have h₁ : p.1 < r := (abs_lt.mp (by simpa [mem_ball, Real.dist_eq] using hp.1)).2
  have h₂ : p.2 < r := (abs_lt.mp (by simpa [mem_ball, Real.dist_eq] using hp.2)).2
  have hscale : 0 < 1 - (p.1+p.2) := by linarith
  have ht : seamTime rev (p.1+p.2) * (1 - seamTime rev (p.1+p.2)) =
      (p.1+p.2) * (1-(p.1+p.2)) := by
    cases rev
    · rfl
    · simp only [seamTime, ite_true]
      ring
  dsimp only
  rw [ht]
  refine ⟨?_, ?_⟩
  · exact ⟨fun h => (mul_eq_zero.mp h).resolve_right hscale.ne',
      fun h => by rw [h, zero_mul]⟩
  · constructor
    · intro h
      have hh := mul_right_cancel₀ hscale.ne' h
      linarith
    · intro h
      rw [h, zero_add]

private theorem exact_native_corner_axes
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    {old : PartialDiffeomorph Poincare4D.H3.OriginalCorner.IFour JFour
      Poincare4D.H3.OriginalCorner.Four X ∞} {oldRadius R : ℝ}
    {S : CellBoundary 3 → X} {g : ℂ → X} {Γ : ℝ → CellBoundary 3} {Δ : ℝ → ℂ}
    {rev : Bool} (N : NativeCorner old oldRadius S g R Γ Δ rev)
    {q : Plane} (hq : q ∈ ball (0 : ℝ) N.data.radius ×ˢ ball (0 : ℝ) N.data.radius) :
    let x := originalPairCornerMap S g Γ Δ rev N.data.chart q
    (x ∈ range S ↔ q.2 = 0) ∧ (x ∈ g '' closedBall (0 : ℂ) R ↔ q.1 = 0) := by
  let qC : Poincare4D.H3.OriginalCorner.Four := ((q.1 : ℂ), (q.2 : ℂ))
  let x := originalPairCornerMap S g Γ Δ rev N.data.chart q
  change (x ∈ range S ↔ q.2=0) ∧ (x ∈ g '' closedBall (0 : ℂ) R ↔ q.1=0)
  have ht : swappedCoordinates qC ∈ N.data.chart.target := by
    rw [N.target_eq]
    exact ⟨qC, real_square_to_polydisk hq, rfl⟩
  have hInv : N.data.chart.symm (swappedCoordinates qC) = x := by
    rw [N.inverse_eq, swappedCoordinates.symm_apply_apply]
    exact (N.map_eq hq).symm
  have hx : x ∈ N.data.chart.source := hInv ▸ N.data.chart.map_target ht
  have hr : N.data.chart x = swappedCoordinates qC := by
    rw [← hInv]
    exact N.data.chart.toPartialEquiv.right_inv ht
  have ha := N.data.axes x hx
  rw [hr] at ha
  change (x ∈ range S ↔ realPlaneCoordinates (q.2 : ℂ) = 0) ∧
    (x ∈ g '' closedBall (0 : ℂ) R ↔ realPlaneCoordinates (q.1 : ℂ) = 0) at ha
  simpa only [ContinuousLinearEquiv.map_eq_zero_iff, Complex.ofReal_eq_zero] using ha

/-- Literal corner range reads, in the physical lens chart, on the complete
real square inside the chosen two-sheet chart. -/
theorem native_corner_lens_sheet_read
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    {old : PartialDiffeomorph Poincare4D.H3.OriginalCorner.IFour JFour
      Poincare4D.H3.OriginalCorner.Four X ∞} {oldRadius R : ℝ}
    {S : CellBoundary 3 → X} {g : ℂ → X} {Γ : ℝ → CellBoundary 3} {Δ : ℝ → ℂ}
    {rev : Bool} (N : NativeCorner old oldRadius S g R Γ Δ rev)
    {q : Plane} (hq : q ∈ ball (0 : ℝ) N.data.radius ×ˢ ball (0 : ℝ) N.data.radius) :
    LensSheetRead (range S) (g '' closedBall (0 : ℂ) R)
      (originalPairCornerMap S g Γ Δ rev N.data.chart q) (seamCornerHomeo rev q) := by
  obtain ⟨hd, ha⟩ := exact_native_corner_axes N hq
  obtain ⟨hL, hU⟩ := corner_lens_axes rev N.data.radius_small hq
  exact ⟨hd.trans hL.symm, ha.trans hU.symm⟩

/-- A pure shoulder has actual chart admission, including its non-axis points. -/
theorem shoulder_in_corner_room {η δ r : ℝ} (hη : 0 < η) (hmax : η ≤ 1/64)
    (hδ : δ ≤ η/8) (hr : 8*η ≤ r) (rev side : Bool) {p : Plane}
    (hp : p ∈ nativeEdgeStrip η δ) (hcut : seamTime rev p.1 < 4*η) :
    p ∈ seamRoom rev side r := by
  have htime : 0 < seamTime rev p.1 := by
    cases rev
    · change 0 < p.1
      linarith [hp.1.1]
    · change 0 < 1-p.1
      linarith [hp.1.2]
  have hscale : 0 < seamScale rev p.1 := by dsimp [seamScale]; linarith
  have hbig : (1:ℝ)/2 < seamScale rev p.1 := by dsimp [seamScale]; linarith
  have hh : |p.2 / seamScale rev p.1| < η := by
    rw [abs_div, abs_of_pos hscale, div_lt_iff₀ hscale]
    have hab : |p.2| < δ := abs_lt.mpr hp.2
    have hm : η/2 < η * seamScale rev p.1 := by nlinarith
    linarith
  have hn : |seamTime rev p.1 - p.2 / seamScale rev p.1| < r := by
    calc
      _ ≤ |seamTime rev p.1| + |p.2 / seamScale rev p.1| := abs_sub _ _
      _ < r := by rw [abs_of_pos htime]; linarith
  have hy : |p.2 / seamScale rev p.1| < r := by linarith
  refine ⟨hscale, ?_⟩
  cases side
  · exact ⟨by simpa [nativeStripCoords, seamToStrip, mem_ball, Real.dist_eq] using hn,
      by simpa only [nativeStripCoords, Bool.false_eq_true, ite_false, ite_true, seamToStrip,
        mem_ball, Real.dist_eq, sub_zero, abs_div] using hy⟩
  · exact ⟨by simpa only [nativeStripCoords, Bool.false_eq_true, ite_false, ite_true, seamToStrip,
        mem_ball, Real.dist_eq, sub_zero, abs_div] using hy,
      by simpa [nativeStripCoords, seamToStrip, mem_ball, Real.dist_eq] using hn⟩

/-- Convert a true shoulder chart back to physical coordinates. -/
theorem native_shoulder_lens_sheet_read
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    {old : PartialDiffeomorph Poincare4D.H3.OriginalCorner.IFour JFour
      Poincare4D.H3.OriginalCorner.Four X ∞} {oldRadius R : ℝ}
    {S : CellBoundary 3 → X} {g : ℂ → X} {Γ : ℝ → CellBoundary 3} {Δ : ℝ → ℂ}
    {rev : Bool} (N : NativeCorner old oldRadius S g R Γ Δ rev)
    (side : Bool) {p : Plane} (hp : p ∈ seamRoom rev side N.data.radius) :
    LensSheetRead (range S) (g '' closedBall (0 : ℂ) R)
      (nativeCornerEdgeRead (originalPairCornerMap S g Γ Δ rev N.data.chart) rev side p)
      (seamEdgeChart side p) := by
  have h := ((nativeWhitneyLensSeamCoordinatesTarget_holds.2 rev).2.2.2
    side N.data.radius N.data.radius_small).2.2.2.1 p hp
  have hq := native_corner_lens_sheet_read N hp.2
  rw [←h, Homeomorph.apply_symm_apply] at hq
  exact hq

/-- The physical gap is greater than the available strip half-width. -/
theorem lens_height_gt_edge_width {η δ : ℝ} (hη : 0 < η)
    (hmax : η ≤ 1/64) (hδ : δ ≤ η/8) {p : Plane}
    (hp : p ∈ nativeEdgeStrip η δ) : p.2 < p.1 * (1-p.1) := by
  have hm : 0 ≤ (p.1-η/2)*(1-η/2-p.1) :=
    mul_nonneg (sub_nonneg.mpr hp.1.1.le) (sub_nonneg.mpr hp.1.2.le)
  have hηmul : 0 ≤ η*(1-η) := mul_nonneg hη.le (by linarith)
  have hgap : η/4 ≤ p.1*(1-p.1) := by nlinarith
  linarith [hp.2.2]

/-- The two pure shoulders and the actual tube read cover the whole edge strip. -/
theorem native_edge_contact_cover {η δ : ℝ} (hη : 0 < η)
    {p : Plane} (hp : p ∈ nativeEdgeStrip η δ) :
    p ∈ edgeBand (η/2) (originalPureLeftEnd η) δ ∨
    p ∈ edgeBand (originalJetLower η) (originalJetUpper η) δ ∨
    p ∈ edgeBand (originalPureRightStart η) (1-η/2) δ := by
  change ((η/2 < p.1 ∧ p.1 < originalPureLeftEnd η) ∧ p.2 ∈ Ioo (-δ) δ) ∨
    ((originalJetLower η < p.1 ∧ p.1 < originalJetUpper η) ∧ p.2 ∈ Ioo (-δ) δ) ∨
    ((originalPureRightStart η < p.1 ∧ p.1 < 1-η/2) ∧ p.2 ∈ Ioo (-δ) δ)
  by_cases hl : p.1 < originalPureLeftEnd η
  · exact Or.inl ⟨⟨hp.1.1, hl⟩, hp.2⟩
  by_cases hr : originalPureRightStart η < p.1
  · exact Or.inr (Or.inr ⟨⟨hr, hp.1.2⟩, hp.2⟩)
  have hl' := le_of_not_gt hl
  have hr' := le_of_not_gt hr
  unfold originalPureLeftEnd at hl'
  unfold originalPureRightStart at hr'
  exact Or.inr (Or.inl ⟨⟨by unfold originalJetLower; linarith,
    by unfold originalJetUpper; linarith⟩, hp.2⟩)

end Poincare4D.H3.OriginalNativeLens
