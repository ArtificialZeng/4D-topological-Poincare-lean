import ActualBoundaryTrack
import NativeClosedIntervalUniqueness

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRadialBoundaryTrackAgreement
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualCriticalSurgeryComplement ActualCriticalShellField ActualCriticalBeltBarrier
open ActualCriticalSafeSlab ActualRadialExteriorPatch ActualSmoothMorseNormalProducts
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open ProperJointHandles OriginalSmoothSphereTubes

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ} {c ρ : ℝ}
  {Dq : MorseChart 5 2 two_le_five c fiveModel g}
  {F : ActualRadialExteriorField Dq (safeSlab Dq ρ) (matchingAnnulus Dq ρ)}
  (Φ : ActualRadialExteriorFlow F)

/-- Only equality of fields ALONG this explicit closed-interval track is
used. No open radial matching neighborhood or trajectory certificate is input. -/
theorem isMIntegralCurveOn_physicalChartTrack
    (hρ : 0<ρ) (hρr : ρ<handleRadius Dq) (η : ℝ)
    (x : incomingActualRegion Dq η)
    (hx : morseNorm 5 (Dq.χ.symm x.val.val)=barrierRadius Dq ρ) :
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
    exact (actualField_radial_on_barrier Dq hρ hρr F _
      (physicalChartTrack_mem_barrier Dq η x hx ht)).symm
  have hD : (mfderiv 𝓘(ℝ,MorseModel 5) nativeModel Dq.χ (physicalModelTrack Dq η x t)).comp
      ((1:ℝ →L[ℝ] ℝ).smulRight (modelRadialField two_le_five (physicalModelTrack Dq η x t))) =
      (1:ℝ →L[ℝ] ℝ).smulRight (F.V (physicalChartTrack Dq η x t)) := by
    apply ContinuousLinearMap.ext
    intro r
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self,map_smul,hr]
    rfl
  exact hD ▸ hc

/-- Native ODE uniqueness identifies the actual complete flow along the
literal barrier trace, including both physical-time endpoints. -/
theorem flow_eq_physicalChartTrack_on_barrier
    (hρ : 0<ρ) (hρr : ρ<handleRadius Dq)
    (hinterior : ∀z∈actualShell Dq,nativeModel.IsInteriorPoint z)
    (η : ℝ) (x : incomingActualRegion Dq η)
    (hx : morseNorm 5 (Dq.χ.symm x.val.val)=barrierRadius Dq ρ)
    {t : ℝ} (ht : t∈Icc (0:ℝ) (3*handleHeight Dq/2)) :
    Φ.flow x.val.val t=physicalChartTrack Dq η x t := by
  have heq := native_Icc_eqOn_left_of_contMDiff
    (IN:=nativeModel) (γ:=physicalChartTrack Dq η x) (γ':=Φ.flow x.val.val)
    (fun s hs => hinterior _ ⟨physicalModelTrack Dq η x s,
      physicalModelTrack_mem_shell Dq η x hs,rfl⟩)
    (F.smooth.of_le (by norm_num))
    (isMIntegralCurveOn_physicalChartTrack (F:=F) hρ hρr η x hx)
    ((Φ.integral x.val.val).isMIntegralCurveOn _)
    (by rw [physicalChartTrack_zero,Φ.initial])
  exact (heq ht).symm

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- The whole actual rb sphere on the incoming level belongs to the genuine
local complement chart with cutoff rho/2. The same-cutoff-rho region would
be disjoint from this sphere, because its positive split norm squared is rho²/2. -/
theorem barrierIncoming_mem_complement
    (hρ : 0<ρ) (hρr : ρ<handleRadius Dq) (x : AttachingLevel Dq)
    (hx : x.val∈barrierSphereTrace Dq ρ) : x∈incomingActualRegion Dq (ρ/2) := by
  obtain ⟨⟨y,hy,hyx⟩,_⟩ := hx
  have hs : y∈Dq.χ.source := Dq.closedBall_subset_source y
    (hy.le.trans (barrierRadius_lt_chart_radii Dq hρ hρr).1.le)
  have hi : Dq.χ.symm x.val=y := by rw [←hyx,Dq.χ.left_inv hs]
  have hf := Dq.normalForm_on y
    (hy.le.trans (barrierRadius_lt_chart_radii Dq hρ hρr).1.le)
  rw [morseNormalForm_split,hyx,x.property] at hf
  have hn := morseNorm_sq_eq_negPart_add_posPart two_le_five y
  rw [hy,barrierRadius_sq] at hn
  have hb := (barrierRadius_bounds Dq hρ hρr).2.2
  refine ⟨?_,?_⟩
  · rw [←hyx]
    exact Dq.χ.map_source hs
  · change splitCoordinates two_le_five (Dq.χ.symm x.val)∈incomingSet _ _ _
    rw [hi]
    refine ⟨?_,?_,?_⟩
    · change ‖negPart two_le_five y‖^2=2*handleHeight Dq+‖posPart two_le_five y‖^2
      linarith
    · change (ρ/2)^2<‖posPart two_le_five y‖^2
      nlinarith [sq_pos_of_pos hρ]
    · change ‖negPart two_le_five y‖^2+‖posPart two_le_five y‖^2<(chartComplementRadius Dq)^2
      nlinarith [barrierRadius_pos Dq ρ,chartComplementRadius_pos Dq,barrierRadius_sq Dq ρ]

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
theorem barrierIncoming_norm (hρ : 0<ρ) (hρr : ρ<handleRadius Dq)
    (x : AttachingLevel Dq) (hx : x.val∈barrierSphereTrace Dq ρ) :
    morseNorm 5 (Dq.χ.symm x.val)=barrierRadius Dq ρ := by
  obtain ⟨⟨y,hy,hyx⟩,_⟩ := hx
  have hs : y∈Dq.χ.source := Dq.closedBall_subset_source y
    (hy.le.trans (barrierRadius_lt_chart_radii Dq hρ hρr).1.le)
  rw [←hyx,Dq.χ.left_inv hs]
  exact hy

section OriginalJoint
variable {f₀ : P→ℝ} {f₁ : U→ℝ} {a b : ℝ} {N : Set (CappedCylinder (U:Set P))}

/-- A real seam equality on the SAME original rb sphere. The original
JointFamily discharges interior geometry; the local cutoff is correctly rho/2.
The asymmetric original crossing duration is exactly 3h/2. -/
theorem joint_endpoint_eq_local_complement_on_barrier
    (J : JointFamily U g f₀ f₁ a b N)
    (q : {z : CappedCylinder (U:Set P) | g z∈Icc a b ∧ IsCriticalPointAt nativeModel g z})
    (hq : J.interior.k q=2) {ρ : ℝ} (hρ : 0<ρ)
    (hρr : ρ<handleRadius (indexTwoChart (J.interior.D q) hq))
    (F : ActualRadialExteriorField (indexTwoChart (J.interior.D q) hq)
      (safeSlab (indexTwoChart (J.interior.D q) hq) ρ)
      (matchingAnnulus (indexTwoChart (J.interior.D q) hq) ρ))
    (Φ : ActualRadialExteriorFlow F)
    (x : AttachingLevel (indexTwoChart (J.interior.D q) hq))
    (hx : x.val∈barrierSphereTrace (indexTwoChart (J.interior.D q) hq) ρ) :
    Φ.flow x.val ((g q.val+handleHeight (indexTwoChart (J.interior.D q) hq)/2)-
      (g q.val-handleHeight (indexTwoChart (J.interior.D q) hq))) =
      (actualMorseComplementHomeomorph (indexTwoChart (J.interior.D q) hq) (ρ/2)
        ⟨x,barrierIncoming_mem_complement hρ hρr x hx⟩).val.val := by
  let Dq := indexTwoChart (J.interior.D q) hq
  let x' : incomingActualRegion Dq (ρ/2) := ⟨x,barrierIncoming_mem_complement hρ hρr x hx⟩
  have hh := attachingHeight_pos Dq
  have he := flow_eq_physicalChartTrack_on_barrier Φ hρ hρr
    (fun z hz => joint_actualShell_native_interior J q hq hz) (ρ/2) x'
    (barrierIncoming_norm hρ hρr x hx)
    (show 3*handleHeight Dq/2∈Icc (0:ℝ) (3*handleHeight Dq/2) from ⟨by positivity,le_rfl⟩)
  have htime : (g q.val+handleHeight Dq/2)-(g q.val-handleHeight Dq)=3*handleHeight Dq/2 := by ring
  rw [htime]
  exact he.trans (physicalChartTrack_endpoint Dq (ρ/2) x')

end OriginalJoint
end Poincare4D.ActualRadialBoundaryTrackAgreement
