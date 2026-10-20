import OuterCollarGeometry
import OuterCollarTrackAgreement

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
open ProperJointHandles OriginalSmoothSphereTubes ActualRadialBoundaryTrackAgreement

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {a b : ℝ} {N : Set (CappedCylinder (U:Set P))}

section LocalComplement
variable {c ρ η : ℝ} {Dq : MorseChart 5 2 two_le_five c fiveModel g}

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- The preexisting SAME-chart local complement map carries the incoming
open collar into the literal outgoing open collar by its exact norm law. -/
theorem localComplement_mem_outerMatchingCollar
    (hρ : 0<ρ) (hρr : ρ<handleRadius Dq)
    (x : incomingActualRegion Dq η) (hx : x.val.val∈outerMatchingCollar Dq ρ) :
    (actualMorseComplementHomeomorph Dq η x).val.val∈outerMatchingCollar Dq ρ := by
  have hb := outerMatchingCollar_norm_bounds hρ hρr x.val.val hx
  have hs := actualMorseComplement_morseNorm_sq Dq η x
  have he : morseNorm 5 (Dq.χ.symm (actualMorseComplementHomeomorph Dq η x).val.val)=
      morseNorm 5 (Dq.χ.symm x.val.val) := by
    nlinarith [show 0≤morseNorm 5 (Dq.χ.symm (actualMorseComplementHomeomorph Dq η x).val.val)
      from norm_nonneg _,show 0≤morseNorm 5 (Dq.χ.symm x.val.val) from norm_nonneg _]
  refine ⟨Dq.χ.symm (actualMorseComplementHomeomorph Dq η x).val.val,?_,?_⟩
  · change barrierRadius Dq ρ<_ ∧ _<outerShellRadius Dq ρ
    rw [he]
    exact hb
  · exact Dq.χ.right_inv (actualMorseComplementHomeomorph Dq η x).property.1

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- The outgoing relative collar is also inhabited, by the actual local
complement image of the explicit incoming tube point. -/
theorem outgoingOuterCollar_nonempty (hρ : 0<ρ) (hρr : ρ<handleRadius Dq) :
    (outgoingOuterCollar Dq ρ).Nonempty := by
  obtain ⟨x,hx⟩ := incomingOuterCollar_nonempty hρ hρr
  let x' : incomingActualRegion Dq (ρ/2) :=
    ⟨x,outerCollarIncoming_mem_complement hρ hρr x hx⟩
  exact ⟨(actualMorseComplementHomeomorph Dq (ρ/2) x').val,
    localComplement_mem_outerMatchingCollar hρ hρr x' hx⟩

end LocalComplement

/-- All incoming points in the genuine exterior OPEN collar have the actual
original-J complete trajectory given by the SAME original chart track.
The original JointFamily supplies true native interior geometry. -/
theorem joint_flow_eq_local_track_on_outer_collar
    (J : JointFamily U g f₀ f₁ a b N)
    (q : {z : CappedCylinder (U:Set P) | g z∈Icc a b ∧ IsCriticalPointAt nativeModel g z})
    (hq : J.interior.k q=2) {ρ : ℝ} (hρ : 0<ρ)
    (hρr : ρ<handleRadius (indexTwoChart (J.interior.D q) hq))
    (F : ActualRadialExteriorField (indexTwoChart (J.interior.D q) hq)
      (safeSlab (indexTwoChart (J.interior.D q) hq) ρ)
      (matchingAnnulus (indexTwoChart (J.interior.D q) hq) ρ))
    (Φ : ActualRadialExteriorFlow F)
    (x : AttachingLevel (indexTwoChart (J.interior.D q) hq))
    (hx : x.val∈outerMatchingCollar (indexTwoChart (J.interior.D q) hq) ρ)
    {t : ℝ} (ht : t∈Icc (0:ℝ) (3*handleHeight (indexTwoChart (J.interior.D q) hq)/2)) :
    Φ.flow x.val t=physicalChartTrack (indexTwoChart (J.interior.D q) hq) (ρ/2)
      ⟨x,outerCollarIncoming_mem_complement hρ hρr x hx⟩ t := by
  let Dq := indexTwoChart (J.interior.D q) hq
  let x' : incomingActualRegion Dq (ρ/2) := ⟨x,outerCollarIncoming_mem_complement hρ hρr x hx⟩
  have hb := outerMatchingCollar_norm_bounds hρ hρr x.val hx
  exact flow_eq_physicalChartTrack_outer Φ hρ hρr
    (fun z hz=>joint_actualShell_native_interior J q hq hz) (ρ/2) x' hb.1.le hb.2.le ht

/-- The genuine exterior open collar is a real SAME-Dq seam for later gluing:
the actual endpoint transport equals the original local complement map at
EVERY incoming collar point. The literal asymmetric duration is 3h/2. -/
theorem joint_endpoint_eq_local_complement_on_outer_collar
    (J : JointFamily U g f₀ f₁ a b N)
    (q : {z : CappedCylinder (U:Set P) | g z∈Icc a b ∧ IsCriticalPointAt nativeModel g z})
    (hq : J.interior.k q=2) {ρ : ℝ} (hρ : 0<ρ)
    (hρr : ρ<handleRadius (indexTwoChart (J.interior.D q) hq))
    (F : ActualRadialExteriorField (indexTwoChart (J.interior.D q) hq)
      (safeSlab (indexTwoChart (J.interior.D q) hq) ρ)
      (matchingAnnulus (indexTwoChart (J.interior.D q) hq) ρ))
    (Φ : ActualRadialExteriorFlow F)
    (x : AttachingLevel (indexTwoChart (J.interior.D q) hq))
    (hx : x.val∈outerMatchingCollar (indexTwoChart (J.interior.D q) hq) ρ) :
    Φ.flow x.val ((g q.val+handleHeight (indexTwoChart (J.interior.D q) hq)/2)-
      (g q.val-handleHeight (indexTwoChart (J.interior.D q) hq))) =
      (actualMorseComplementHomeomorph (indexTwoChart (J.interior.D q) hq) (ρ/2)
        ⟨x,outerCollarIncoming_mem_complement hρ hρr x hx⟩).val.val := by
  let Dq := indexTwoChart (J.interior.D q) hq
  let x' : incomingActualRegion Dq (ρ/2) := ⟨x,outerCollarIncoming_mem_complement hρ hρr x hx⟩
  have he := joint_flow_eq_local_track_on_outer_collar J q hq hρ hρr F Φ x hx
    (show 3*handleHeight Dq/2∈Icc (0:ℝ) (3*handleHeight Dq/2) from
      ⟨by positivity [attachingHeight_pos Dq],le_rfl⟩)
  have htime : (g q.val+handleHeight Dq/2)-(g q.val-handleHeight Dq)=3*handleHeight Dq/2 := by ring
  rw [htime]
  exact he.trans (physicalChartTrack_endpoint Dq (ρ/2) x')

end Poincare4D.ActualRadialOuterCollarAgreement
