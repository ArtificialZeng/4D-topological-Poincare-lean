import ActualBoundaryTrackAgreement

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRadialOuterCollarAgreement
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualCriticalSurgeryComplement ActualCriticalShellField ActualCriticalBeltBarrier
open ActualCriticalSafeSlab ActualRadialExteriorPatch ActualSmoothMorseNormalProducts
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open ActualRadialBoundaryTrackAgreement

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ} {c ρ : ℝ}
  {Dq : MorseChart 5 2 two_le_five c fiveModel g}

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- The explicit physical track preserves the original coordinate radius. -/
theorem physicalModelTrack_norm_eq (η : ℝ) (x : incomingActualRegion Dq η)
    {t : ℝ} (ht : t∈Icc (0:ℝ) (3*handleHeight Dq/2)) :
    morseNorm 5 (physicalModelTrack Dq η x t)=morseNorm 5 (Dq.χ.symm x.val.val) := by
  have hn := splitCrossingTrack_total_norm_sq (attachingHeight_pos Dq) x.property.2
    (physical_time_normalized_mem (attachingHeight_pos Dq) ht)
  rw [←physicalSplitTrack_eq_normalized (attachingHeight_pos Dq)] at hn
  have hs : morseNorm 5 (physicalModelTrack Dq η x t)^2=
      morseNorm 5 (Dq.χ.symm x.val.val)^2 := by
    rw [physicalModelTrack,morseNorm_splitRecombine_sq,hn]
    exact (morseNorm_sq_eq_negPart_add_posPart two_le_five _).symm
  nlinarith [show 0≤morseNorm 5 (physicalModelTrack Dq η x t) from norm_nonneg _,
    show 0≤morseNorm 5 (Dq.χ.symm x.val.val) from norm_nonneg _]

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- The explicit track with rb <= radius <= outer lies throughout the literal
matching annulus AND safe slab. No matching below rb is asserted. -/
theorem physicalChartTrack_mem_matching_safe
    (hρ : 0<ρ) (hρr : ρ<handleRadius Dq) (η : ℝ)
    (x : incomingActualRegion Dq η)
    (hlo : barrierRadius Dq ρ≤morseNorm 5 (Dq.χ.symm x.val.val))
    (hup : morseNorm 5 (Dq.χ.symm x.val.val)≤outerShellRadius Dq ρ)
    {t : ℝ} (ht : t∈Icc (0:ℝ) (3*handleHeight Dq/2)) :
    physicalChartTrack Dq η x t∈matchingAnnulus Dq ρ ∩ safeSlab Dq ρ := by
  have hn := physicalModelTrack_norm_eq η x ht
  have ho := shellRadii_order Dq hρ hρr
  have houter := (outerShellRadius_lt_chartRadii Dq hρ hρr).1
  have hs : physicalModelTrack Dq η x t∈Dq.χ.source :=
    Dq.closedBall_subset_source _ ((hn.le.trans hup).trans houter.le)
  have hheight : physicalChartTrack Dq η x t∈criticalSlab Dq := by
    change g (physicalChartTrack Dq η x t)∈Icc (c-handleHeight Dq) (c+handleHeight Dq/2)
    rw [physicalChartTrack_value Dq η x ht]
    constructor <;> linarith [ht.1,ht.2]
  refine ⟨⟨⟨physicalModelTrack Dq η x t,⟨?_,?_⟩,rfl⟩,hheight⟩,hheight,?_⟩
  · change innerShellRadius Dq ρ≤morseNorm 5 (physicalModelTrack Dq η x t)
    rw [hn]
    exact ho.2.1.le.trans hlo
  · change morseNorm 5 (physicalModelTrack Dq η x t)≤outerShellRadius Dq ρ
    rw [hn]
    exact hup
  · rintro ⟨z,hz,heq⟩
    change morseNorm 5 z<barrierRadius Dq ρ at hz
    have hzsource : z∈Dq.χ.source := Dq.closedBall_subset_source z
      (hz.le.trans ((barrierRadius_lt_chart_radii Dq hρ hρr).1.le))
    have hzy : z=physicalModelTrack Dq η x t := Dq.χ.injOn hzsource hs heq
    rw [hzy,hn] at hz
    exact (not_lt_of_ge hlo) hz

variable {F : ActualRadialExteriorField Dq (safeSlab Dq ρ) (matchingAnnulus Dq ρ)}

omit [T2Space P] in
theorem actualField_radial_on_physicalChartTrack_outer
    (hρ : 0<ρ) (hρr : ρ<handleRadius Dq) (η : ℝ)
    (x : incomingActualRegion Dq η)
    (hlo : barrierRadius Dq ρ≤morseNorm 5 (Dq.χ.symm x.val.val))
    (hup : morseNorm 5 (Dq.χ.symm x.val.val)≤outerShellRadius Dq ρ)
    {t : ℝ} (ht : t∈Icc (0:ℝ) (3*handleHeight Dq/2)) :
    F.V (physicalChartTrack Dq η x t)=chartRadialField Dq (physicalChartTrack Dq η x t) :=
  F.radial _ (physicalChartTrack_mem_matching_safe hρ hρr η x hlo hup ht)

omit [T2Space P] in
/-- Equality of the fields is proved on the explicit entire track from its
constant radius and actual A-intersect-K matching, then the native ODE holds. -/
theorem isMIntegralCurveOn_physicalChartTrack_outer
    (hρ : 0<ρ) (hρr : ρ<handleRadius Dq) (η : ℝ)
    (x : incomingActualRegion Dq η)
    (hlo : barrierRadius Dq ρ≤morseNorm 5 (Dq.χ.symm x.val.val))
    (hup : morseNorm 5 (Dq.χ.symm x.val.val)≤outerShellRadius Dq ρ) :
    IsMIntegralCurveOn (physicalChartTrack Dq η x) F.V
      (Icc (0:ℝ) (3*handleHeight Dq/2)) := by
  intro t ht
  have hs := physicalModelTrack_mem_shell Dq η x ht
  have hm : HasMFDerivWithinAt 𝓘(ℝ,ℝ) 𝓘(ℝ,MorseModel 5)
      (physicalModelTrack Dq η x) (Icc (0:ℝ) (3*handleHeight Dq/2)) t
      ((1:ℝ →L[ℝ] ℝ).smulRight (modelRadialField two_le_five (physicalModelTrack Dq η x t))) :=
    (hasDerivAt_physicalModelTrack Dq η x ht).hasDerivWithinAt.hasFDerivWithinAt.hasMFDerivWithinAt
  have hc := ((native_contMDiffAt_chart Dq hs).mdifferentiableAt (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt t hm
  have hr : mfderiv 𝓘(ℝ,MorseModel 5) nativeModel Dq.χ (physicalModelTrack Dq η x t)
      (modelRadialField two_le_five (physicalModelTrack Dq η x t)) =
      F.V (physicalChartTrack Dq η x t) := by
    rw [←chartRadialField_apply_chart Dq hs]
    exact (actualField_radial_on_physicalChartTrack_outer (F:=F) hρ hρr η x hlo hup ht).symm
  have hD : (mfderiv 𝓘(ℝ,MorseModel 5) nativeModel Dq.χ (physicalModelTrack Dq η x t)).comp
      ((1:ℝ →L[ℝ] ℝ).smulRight (modelRadialField two_le_five (physicalModelTrack Dq η x t))) =
      (1:ℝ →L[ℝ] ℝ).smulRight (F.V (physicalChartTrack Dq η x t)) := by
    apply ContinuousLinearMap.ext
    intro r
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self,map_smul,hr]
    rfl
  exact hD ▸ hc

/-- Native closed-interval ODE uniqueness proves the actual complete flow is
this same-chart track for EVERY radius in the exterior matching interval. -/
theorem flow_eq_physicalChartTrack_outer
    (Φ : ActualRadialExteriorFlow F) (hρ : 0<ρ) (hρr : ρ<handleRadius Dq)
    (hinterior : ∀z∈actualShell Dq,nativeModel.IsInteriorPoint z)
    (η : ℝ) (x : incomingActualRegion Dq η)
    (hlo : barrierRadius Dq ρ≤morseNorm 5 (Dq.χ.symm x.val.val))
    (hup : morseNorm 5 (Dq.χ.symm x.val.val)≤outerShellRadius Dq ρ)
    {t : ℝ} (ht : t∈Icc (0:ℝ) (3*handleHeight Dq/2)) :
    Φ.flow x.val.val t=physicalChartTrack Dq η x t := by
  have heq := native_Icc_eqOn_left_of_contMDiff
    (IN:=nativeModel) (γ:=physicalChartTrack Dq η x) (γ':=Φ.flow x.val.val)
    (fun s hs => hinterior _ ⟨physicalModelTrack Dq η x s,
      physicalModelTrack_mem_shell Dq η x hs,rfl⟩)
    (F.smooth.of_le (by norm_num))
    (isMIntegralCurveOn_physicalChartTrack_outer (F:=F) hρ hρr η x hlo hup)
    ((Φ.integral x.val.val).isMIntegralCurveOn _)
    (by rw [physicalChartTrack_zero,Φ.initial])
  exact (heq ht).symm

end Poincare4D.ActualRadialOuterCollarAgreement
