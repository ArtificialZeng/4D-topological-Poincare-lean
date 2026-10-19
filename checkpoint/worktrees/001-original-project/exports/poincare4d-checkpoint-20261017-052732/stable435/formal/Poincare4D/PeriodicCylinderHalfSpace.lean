import Poincare4D.CutSeamCornerFlat
import Poincare4D.OpenCoordinateComparison

/-! Actual local cylinder coordinates on AddCircle 1 times the complex
plane. No radius or periodic-family inverse neighborhood is selected here. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.PeriodicCylinderHalfSpace
open Set Metric Topology
open BoundaryPhaseCoordinates
abbrev Base := AddCircle (1:ℝ)
abbrev Spatial := (ℝ × ℝ) × ℝ
abbrev Source (δ : ℝ) := (AngleWindow × Iio δ) × AngleWindow

def circleWindow (z : Base) (a : AngleWindow) : Base :=
  z + (AddCircle.homeomorphCircle (by norm_num : (1:ℝ) ≠ 0)).symm
    (phaseCircleHomeomorph (phaseWindow 0 a))

theorem isOpenEmbedding_circleWindow (z : Base) : IsOpenEmbedding (circleWindow z) :=
  (Homeomorph.addLeft z).isOpenEmbedding.comp
    ((AddCircle.homeomorphCircle (by norm_num : (1:ℝ) ≠ 0)).symm.isOpenEmbedding.comp
      (phaseCircleHomeomorph.isOpenEmbedding.comp (isOpenEmbedding_phaseWindow 0)))

theorem circleWindow_zero (z : Base) : circleWindow z zeroAngle = z := by
  let e : Base ≃ₜ Circle := AddCircle.homeomorphCircle (by norm_num : (1:ℝ) ≠ 0)
  have h0 : e 0 = 1 := by simp [e,AddCircle.homeomorphCircle_apply]
  have he : e.symm 1 = 0 := by rw [←h0,Homeomorph.symm_apply_apply]
  change z + e.symm (Circle.exp (0+(zeroAngle:ℝ))) = z
  rw [show (zeroAngle:ℝ)=0 from rfl,add_zero,Circle.exp_zero,he,add_zero]

def parameterMap (δ : ℝ) (z : Base) (c : ℝ) : Source δ → Base × ℂ :=
  Prod.map (circleWindow z) (CutSeamCornerFlat.radialMap δ c) ∘
    Homeomorph.prodAssoc AngleWindow (Iio δ) AngleWindow

theorem isOpenEmbedding_parameterMap (δ : ℝ) (z : Base) (c : ℝ) :
    IsOpenEmbedding (parameterMap δ z c) :=
  ((isOpenEmbedding_circleWindow z).prodMap (CutSeamCornerFlat.isOpenEmbedding_radialMap δ c)).comp
    (Homeomorph.prodAssoc AngleWindow (Iio δ) AngleWindow).isOpenEmbedding

def flatMap (δ : ℝ) (p : Source δ) : Spatial := (((p.1.1:ℝ),(p.1.2:ℝ)),(p.2:ℝ))

theorem isOpenEmbedding_flatMap (δ : ℝ) : IsOpenEmbedding (flatMap δ) :=
  (isOpen_Ioo.isOpenEmbedding_subtypeVal.prodMap isOpen_Iio.isOpenEmbedding_subtypeVal).prodMap
    isOpen_Ioo.isOpenEmbedding_subtypeVal

theorem normal_bound_iff (δ : ℝ) (z : Base) (c : ℝ) (p : Source δ) :
    ‖(parameterMap δ z c p).2‖ ≤ δ ↔ 0 ≤ (flatMap δ p).1.2 := by
  change ‖CutSeamCornerFlat.radialMap δ c (p.1.2,p.2)‖ ≤ δ ↔ 0 ≤ (p.1.2:ℝ)
  rw [CutSeamCornerFlat.norm_radialMap]
  constructor <;> intro h <;> linarith

def center (δ : ℝ) (hδ : 0 < δ) : Source δ := ((zeroAngle,⟨0,hδ⟩),zeroAngle)

theorem flatMap_center (δ : ℝ) (hδ : 0 < δ) : flatMap δ (center δ hδ) = ((0,0),0) := rfl

theorem parameterMap_center (δ : ℝ) (hδ : 0 < δ) (z : Base) (c : ℝ) :
    parameterMap δ z c (center δ hδ) = (z,δ • (Circle.exp c:ℂ)) := by
  apply Prod.ext
  · exact circleWindow_zero z
  · change (δ-(0:ℝ)) • (phaseWindow c zeroAngle:ℂ) = _
    rw [sub_zero,phaseWindow_zero]

def chart (δ : ℝ) (hδ : 0 < δ) (z : Base) (c : ℝ) :
    OpenPartialHomeomorph (Base × ℂ) Spatial := by
  letI : Nonempty (Source δ) := ⟨center δ hδ⟩
  exact OpenCoordinateComparison.comparison (parameterMap δ z c) (flatMap δ)
    (isOpenEmbedding_parameterMap δ z c) (isOpenEmbedding_flatMap δ)

theorem chart_source (δ : ℝ) (hδ : 0 < δ) (z : Base) (c : ℝ) :
    (chart δ hδ z c).source = range (parameterMap δ z c) := by
  let : Nonempty (Source δ) := ⟨center δ hδ⟩
  exact OpenCoordinateComparison.comparison_source _ _ _ _

theorem chart_apply (δ : ℝ) (hδ : 0 < δ) (z : Base) (c : ℝ) (p : Source δ) :
    chart δ hδ z c (parameterMap δ z c p) = flatMap δ p := by
  let : Nonempty (Source δ) := ⟨center δ hδ⟩
  exact OpenCoordinateComparison.comparison_apply _ _ _ _ p

theorem mem_chart_source (δ : ℝ) (hδ : 0 < δ) (z : Base) (c : ℝ) (p : Source δ) :
    parameterMap δ z c p ∈ (chart δ hδ z c).source := by
  rw [chart_source]
  exact mem_range_self p

theorem chart_center (δ : ℝ) (hδ : 0 < δ) (z : Base) (c : ℝ) :
    chart δ hδ z c (parameterMap δ z c (center δ hδ)) = ((0,0),0) := by
  rw [chart_apply,flatMap_center]

theorem normal_bound_iff_chart_nonneg (δ : ℝ) (hδ : 0 < δ) (z : Base) (c : ℝ)
    {p : Base × ℂ} (hp : p ∈ (chart δ hδ z c).source) :
    ‖p.2‖ ≤ δ ↔ 0 ≤ (chart δ hδ z c p).1.2 := by
  rw [chart_source] at hp
  obtain ⟨q,rfl⟩ := hp
  rw [chart_apply]
  exact normal_bound_iff δ z c q

/-- Every original closed-cylinder boundary point admits a genuine local
half-space chart, with no restriction on its circle coordinate or phase. -/
theorem exists_cylinder_halfSpace_chart (δ : ℝ) (hδ : 0 < δ) (z : Base)
    (w : sphere (0:ℂ) δ) :
    ∃ e : OpenPartialHomeomorph (Base × ℂ) Spatial,
      (z,(w:ℂ)) ∈ e.source ∧ e (z,(w:ℂ)) = ((0,0),0) ∧
      ∀ p ∈ e.source, ‖p.2‖ ≤ δ ↔ 0 ≤ (e p).1.2 := by
  obtain ⟨c,hc⟩ := PlumbingCorner.exists_radiusWindow_center δ hδ w
  have hn : δ • (Circle.exp c:ℂ) = (w:ℂ) := by
    simpa only [radiusWindow_zero] using congrArg (fun q : sphere (0:ℂ) δ => (q:ℂ)) hc
  have hp : parameterMap δ z c (center δ hδ) = (z,(w:ℂ)) := by
    rw [parameterMap_center,hn]
  refine ⟨chart δ hδ z c,?_,?_,fun _ he => normal_bound_iff_chart_nonneg δ hδ z c he⟩
  · rw [←hp]
    exact mem_chart_source δ hδ z c _
  · rw [←hp,chart_center]

end Poincare4D.PeriodicCylinderHalfSpace
