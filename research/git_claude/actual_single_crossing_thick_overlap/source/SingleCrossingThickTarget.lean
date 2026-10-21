import ActualCommonLevelComponent

/-!
# CL-ACTUAL-SINGLE-CROSSING-THICK-OVERLAP frozen target (CP1, CP2)

Contract `6e65f4bee`. The binder is the original-band binder of
`ActualTransverseSphereCornerChart.exists_actual_band_corner_chart`. It consists of the SAME original index-2/3 charts
`D₂`, `D₃`, their source-level memberships, the SAME `B : SmoothTransportFamily U g hg a b R` and the regular level
`FullLevel U g t`. The spheres are the existing whole `bandBeltSphere` and `bandAttachingSphere`; `T₂` and `T₃` are
their existing full band normal tubes.

* **CP1** (`narrowFaceTarget`).
  - For `0 < δ < handleRadius D₃` and EVERY `uv : AttachingRegion 3 2`, the literal old
    `handleAttaching D₃ (u, (δ/r₃) • v)` equals the original `attachingTubeMap D₃ (δ • v, u)` and lies on the old
    lower level.
  - Its SAME-`B` transport is the transported attaching tube at `(δ • v, u)`.
  - The whole transported face is EXACTLY the closed whole tube `attachingThick … δ`, rim included.
* **CP2** (`thickOverlapTarget`).
  - The raw extra inputs are an actual meeting `β u = α v`, GLOBAL singleton incidence
    `range β ∩ range α = {β u}`, and actual transversality `MeetTransverseAt β α u v h`. Global singleton incidence
    is a substantive FUTURE Whitney/DET input; it is not proved here.
  - From these, an actual corner chart `C` for the SAME tubes is produced, together with `δ`.
  - The WHOLE closed thick overlap `beltThick δ ∩ range attach3δ` lies in `C.source`, and `C` maps it EXACTLY onto
    the closed bidisk `closedBall 0 δ ×ˢ closedBall 0 δ`, which lies in `C.target`.

No desired overlap, radius, product or reparametrization certificate is an input. This is NOT the first-handle trace,
M3, Whitney/DET or cancellation.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical

namespace Poincare4D.SingleCrossingThickOverlap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment DifferentialGeometry.Topology.Morse.CellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualSmoothMorseNormalProducts ActualMorseSphereNormalFraming
open ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport RegularLevelSmoothTransport
open OriginalSmoothSphereTubes FramedSphereTransport
open ActualTransverseSphereCornerChart TransverseSphereIntersections NormalTubeParallelTransversality

/-- The literal narrowed normal parameter `(δ/r) • v` of the ORIGINAL attaching region, as a `ClosedCell 2` point. -/
def narrowCell {r δ : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ) (hδr : δ ≤ r) (v : ClosedCell 2) : ClosedCell 2 :=
  ⟨(δ/r) • v.val, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hδ hr.le)]
    exact (mul_le_of_le_one_right (div_nonneg hδ hr.le) v.2).trans ((div_le_one hr).2 hδr)⟩

/-- The tube normal parameter `δ • v` (`‖v‖ ≤ 1`, `δ < r`) in the open normal ball of radius `r`. -/
def thickNormal {r δ : ℝ} (hδ : 0 ≤ δ) (hδr : δ < r) (v : ClosedCell 2) : NormalBall r :=
  ⟨δ • v.val, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ]
    exact lt_of_le_of_lt (mul_le_of_le_one_right hδ v.2) hδr⟩

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g} {a b : ℝ} {R : RegularBand U g a b} {c₂ c₃ : ℝ}

/-- The CLOSED whole transported belt tube of normal radius `δ`: every original normal parameter `‖n‖ ≤ δ`,
including the rim. -/
def beltThick (D₂ : MorseChart 5 2 two_le_five c₂ fiveModel g) (h₂ : c₂+(handleRadius D₂)^2/2 ∈ Icc a b)
    (B : SmoothTransportFamily U g hg a b R) (t : ℝ) (ht : t ∈ Icc a b) (δ : ℝ) : Set (FullLevel U g t) :=
  let _ := bandLevelChartedSpace R hg (c₂+(handleRadius D₂)^2/2) h₂
  let _ := bandLevelChartedSpace R hg t ht
  {x | ∃ w : NormalSphereProduct (handleRadius D₂), ‖w.1.val‖ ≤ δ ∧ (bandBeltTube D₂ h₂ B t ht w).val = x}

/-- The CLOSED whole transported attaching tube of normal radius `δ`. -/
def attachingThick (D₃ : MorseChart 5 3 three_le_five c₃ fiveModel g) (h₃ : c₃-handleHeight D₃ ∈ Icc a b)
    (B : SmoothTransportFamily U g hg a b R) (t : ℝ) (ht : t ∈ Icc a b) (δ : ℝ) : Set (FullLevel U g t) :=
  let _ := bandLevelChartedSpace R hg (c₃-handleHeight D₃) h₃
  let _ := bandLevelChartedSpace R hg t ht
  {x | ∃ w : NormalSphereProduct (handleRadius D₃), ‖w.1.val‖ ≤ δ ∧ (bandAttachingTube D₃ h₃ B t ht w).val = x}

/-- The narrowed ORIGINAL 3-handle attaching face: the literal old `handleAttaching D₃` on
`(u, (δ/r₃) • v)`, on the exact old lower level, transported to level `t` by the SAME `B`. -/
def attach3δ (D₃ : MorseChart 5 3 three_le_five c₃ fiveModel g) (h₃ : c₃-handleHeight D₃ ∈ Icc a b)
    (B : SmoothTransportFamily U g hg a b R) (t : ℝ) (ht : t ∈ Icc a b) {δ : ℝ} (hδ : 0 < δ)
    (hδr : δ < handleRadius D₃) (uv : AttachingRegion 3 2) : FullLevel U g t :=
  B.maps _ h₃ t ht
    ⟨handleAttaching D₃ (uv.1, narrowCell (beltNormalRadius_pos D₃) hδ.le hδr.le uv.2), handleAttaching_value D₃ _⟩

/-- CP1: the whole narrowed ORIGINAL attaching face is literally the original attaching tube with normal `δ • v`,
and its SAME-`B` image is exactly the closed whole attaching tube of radius `δ`. -/
def narrowFaceTarget : Prop :=
  ∀ (D₃ : MorseChart 5 3 three_le_five c₃ fiveModel g) (h₃ : c₃-handleHeight D₃ ∈ Icc a b)
    (B : SmoothTransportFamily U g hg a b R) (t : ℝ) (ht : t ∈ Icc a b) (δ : ℝ) (hδ : 0 < δ)
    (hδr : δ < handleRadius D₃),
  (∀ uv : AttachingRegion 3 2,
    handleAttaching D₃ (uv.1, narrowCell (beltNormalRadius_pos D₃) hδ.le hδr.le uv.2) =
      (attachingTubeMap D₃ (thickNormal hδ.le hδr uv.2, uv.1)).val) ∧
  (∀ uv : AttachingRegion 3 2,
    g (handleAttaching D₃ (uv.1, narrowCell (beltNormalRadius_pos D₃) hδ.le hδr.le uv.2)) = c₃-handleHeight D₃) ∧
  (let _ := bandLevelChartedSpace R hg (c₃-handleHeight D₃) h₃
   let _ := bandLevelChartedSpace R hg t ht
   ∀ uv : AttachingRegion 3 2,
    attach3δ D₃ h₃ B t ht hδ hδr uv = (bandAttachingTube D₃ h₃ B t ht (thickNormal hδ.le hδr uv.2, uv.1)).val) ∧
  range (attach3δ D₃ h₃ B t ht hδ hδr) = attachingThick D₃ h₃ B t ht δ

/-- CP2: at an actual single transverse crossing (meeting, GLOBAL singleton incidence and transversality are raw
inputs), the WHOLE closed thick overlap of the belt tube with the narrowed original attaching face is carried by
the produced actual corner chart EXACTLY onto one closed standard bidisk. -/
def thickOverlapTarget : Prop :=
  ∀ (D₂ : MorseChart 5 2 two_le_five c₂ fiveModel g) (h₂ : c₂+(handleRadius D₂)^2/2 ∈ Icc a b)
    (D₃ : MorseChart 5 3 three_le_five c₃ fiveModel g) (h₃ : c₃-handleHeight D₃ ∈ Icc a b)
    (B : SmoothTransportFamily U g hg a b R) (t : ℝ) (ht : t ∈ Icc a b),
  let _ := bandLevelChartedSpace R hg (c₂+(handleRadius D₂)^2/2) h₂
  let _ := bandLevelChartedSpace R hg (c₃-handleHeight D₃) h₃
  let _ := bandLevelChartedSpace R hg t ht
  let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g t) := actualFullLevel_isManifold U g hg t
    (bandInteriorRegular R t ht) (bandBottomRegular R t ht) (bandTopRegular R t ht)
  let O₂ := transportedTubeOpen (B.maps _ h₂ t ht) (beltTubeOpen U g D₂)
  let O₃ := transportedTubeOpen (B.maps _ h₃ t ht) (attachingTubeOpen U g D₃)
  let T₂ := bandBeltTube D₂ h₂ B t ht
  let T₃ := bandAttachingTube D₃ h₃ B t ht
  let z₂ : NormalBall (handleRadius D₂) := ⟨0, by simpa using beltNormalRadius_pos D₂⟩
  let z₃ : NormalBall (handleRadius D₃) := ⟨0, by simpa using beltNormalRadius_pos D₃⟩
  ∀ (u v : CellBoundary 3) (h : bandBeltSphere D₂ h₂ B t ht u = bandAttachingSphere D₃ h₃ B t ht v),
    range (bandBeltSphere D₂ h₂ B t ht) ∩ range (bandAttachingSphere D₃ h₃ B t ht) =
      {bandBeltSphere D₂ h₂ B t ht u} →
    MeetTransverseAt (bandBeltSphere D₂ h₂ B t ht) (bandAttachingSphere D₃ h₃ B t ht) u v h →
    ∃ (δ : ℝ) (hδ : 0 < δ) (_ : δ < handleRadius D₂) (hδ₃ : δ < handleRadius D₃)
      (C : ActualCornerChart O₂ T₂ O₃ T₃ z₂ z₃ (bandBeltSphere D₂ h₂ B t ht u)),
      (∀ x ∈ C.chart.source, (C.chart x).1 = 0 ↔ x ∈ range (bandBeltSphere D₂ h₂ B t ht)) ∧
      (∀ x ∈ C.chart.source, (C.chart x).2 = 0 ↔ x ∈ range (bandAttachingSphere D₃ h₃ B t ht)) ∧
      (∀ uv : AttachingRegion 3 2, attach3δ D₃ h₃ B t ht hδ hδ₃ uv = (T₃ (thickNormal hδ.le hδ₃ uv.2, uv.1)).val) ∧
      range (attach3δ D₃ h₃ B t ht hδ hδ₃) = attachingThick D₃ h₃ B t ht δ ∧
      beltThick D₂ h₂ B t ht δ ∩ range (attach3δ D₃ h₃ B t ht hδ hδ₃) ⊆ C.chart.source ∧
      closedBall (0:E2) δ ×ˢ closedBall (0:E2) δ ⊆ C.chart.target ∧
      C.chart '' (beltThick D₂ h₂ B t ht δ ∩ range (attach3δ D₃ h₃ B t ht hδ hδ₃)) =
        closedBall (0:E2) δ ×ˢ closedBall (0:E2) δ

end Poincare4D.SingleCrossingThickOverlap

#print Poincare4D.SingleCrossingThickOverlap.narrowFaceTarget
#print Poincare4D.SingleCrossingThickOverlap.thickOverlapTarget
