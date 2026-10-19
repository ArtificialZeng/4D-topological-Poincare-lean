import NativeRegularTubeSmooth

noncomputable section
set_option autoImplicit false
open Set Metric Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualSmoothMorseNormalProducts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open ActualMorseLevelSpheres

/-- Actual identity transport into an equal-set canonical atlas. -/
theorem equalSet_map_smooth {Y E H Z F G : Type} [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)
    [TopologicalSpace Z] [ChartedSpace G Z]
    {S T : Set Y} (h : S=T) [ChartedSpace H T] (a : Z→S)
    (ha : ContMDiff J I ∞ (Homeomorph.setCongr h ∘ a)) :
    let _ := equalSetChartedSpace (H:=H) h
    ContMDiff J I ∞ a := by
  subst T
  exact ha

variable {F G Z : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace Z] [ChartedSpace G Z]

/-- Reverse smooth factor into the TRUE canonical old S2. -/
theorem cellBoundary3_factor_smooth [IsManifold J ∞ Z]
    (a : Z→E3) (ha : ContMDiff J 𝓘(ℝ,E3) ∞ a) (hn : ∀z,‖a z‖=1) :
    ContMDiff J 𝓘(ℝ,E2) ∞ (fun z=> (⟨a z,hn z⟩ : CellBoundary 3)) := by
  apply equalSet_map_smooth 𝓘(ℝ,E2) J cellBoundary3_set_eq_sphere
  exact ha.codRestrict_sphere (fun z => mem_sphere_zero_iff_norm.mpr (hn z))

/-- The genuine open-ball atlas gives a smooth factor from its actual values. -/
theorem normalBall_factor_smooth (r : ℝ) (a : Z→E2)
    (ha : ContMDiff J 𝓘(ℝ,E2) ∞ a) (hn : ∀z,‖a z‖<r) :
    ContMDiff J 𝓘(ℝ,E2) ∞ (fun z=> (⟨a z,hn z⟩ : NormalBall r)) :=
  (ContMDiff.subtypeVal_comp_iff (normalBallOpen r) (fun z=>⟨a z,hn z⟩)).mp ha

/-- The ORIGINAL positive-side inverse coordinates have no pole globally. -/
theorem contDiff_beltModelCoordinates {r : ℝ} (hr : 0<r) :
    ContDiff ℝ ∞ (beltModelCoordinates two_le_five r) := by
  have hneg : ContDiff ℝ ∞ (negPart two_le_five) := (negPartCLM two_le_five).contDiff
  have hpos : ContDiff ℝ ∞ (posPart two_le_five) := (posPartCLM two_le_five).contDiff
  have harg : ContDiff ℝ ∞ (fun y : MorseModel 5 => r^2+‖negPart two_le_five y‖^2) :=
    contDiff_const.add ((contDiff_norm_sq ℝ).comp hneg)
  have hs := harg.sqrt (fun y => (show 0<r^2+‖negPart two_le_five y‖^2 by positivity).ne')
  exact hneg.prodMk ((hs.inv (fun y=> (show 0<Real.sqrt (r^2+‖negPart two_le_five y‖^2) by positivity).ne')).smul hpos)

/-- The ORIGINAL negative-side inverse coordinates have no pole globally. -/
theorem contDiff_attachingModelCoordinates {r : ℝ} (hr : 0<r) :
    ContDiff ℝ ∞ (attachingModelCoordinates three_le_five r) := by
  have hpos : ContDiff ℝ ∞ (posPart three_le_five) := (posPartCLM three_le_five).contDiff
  have hneg : ContDiff ℝ ∞ (negPart three_le_five) := (negPartCLM three_le_five).contDiff
  have harg : ContDiff ℝ ∞ (fun y : MorseModel 5 => r^2+‖posPart three_le_five y‖^2) :=
    contDiff_const.add ((contDiff_norm_sq ℝ).comp hpos)
  have hs := harg.sqrt (fun y => (show 0<r^2+‖posPart three_le_five y‖^2 by positivity).ne')
  exact hpos.prodMk ((hs.inv (fun y=> (show 0<Real.sqrt (r^2+‖posPart three_le_five y‖^2) by positivity).ne')).smul hneg)

end Poincare4D.ActualSmoothMorseNormalProducts
