import H2FSidedFacesR3
import H2FSidedDescentR3

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2F.SidedCarrier
open H2R5 Section10Skeleton ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap B2S
open TriadContractR5.Cylinder (E1 P X)
open TriadContractR51.Cylinder (noHandles51)

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
local instance : IsManifold fiveModel ∞ (W fullCap) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

private def xCoord : E1 ≃L[ℝ] ℝ :=
  (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.piUnique ℝ (fun _ : Fin 1 => ℝ))
private def abscissa (x : W fullCap) : ℝ := xCoord x.val.1.1
private theorem abscissa_cont : Continuous abscissa :=
  xCoord.continuous.comp (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))
private theorem abscissa_final (x : X) : abscissa (sidedFinal x) = (x.1.1 : ℝ) :=
  xCoord.apply_symm_apply _
private def interiorBand : Set (W fullCap) :=
  abscissa ⁻¹' Icc (1/4) (3/4) ∩ sidedHeight ⁻¹' Icc (1/4) (3/4)
private def fixedBand : Set (W fullCap) := interiorBandᶜ

private theorem fixedBand_open : IsOpen fixedBand :=
  ((isClosed_Icc.preimage abscissa_cont).inter
    (isClosed_Icc.preimage sidedHeight_smooth.continuous)).isOpen_compl

private theorem fixedBand_contains : sidedCore.imageTriad.boundary ⊆ fixedBand := by
  rintro _ ((⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩) | ⟨x,hx,rfl⟩) hb
  · change x.2 = 0 at hx
    have h := hb.2.1
    change (1/4 : ℝ) ≤ (x.2 : ℝ) at h
    rw [hx] at h
    norm_num at h
  · change x.1.1 = 0 ∨ x.1.1 = 1 at hx
    have h := hb.1
    change abscissa (sidedFinal x) ∈ Icc (1/4) (3/4) at h
    have h' : (x.1.1 : ℝ) ∈ Icc (1/4) (3/4) :=
      Eq.mp (congrArg (· ∈ Icc (1/4 : ℝ) (3/4)) (abscissa_final (show X from x))) h
    rcases hx with hx | hx <;> rw [hx] at h' <;> norm_num at h'
  · change x.2 = 1 at hx
    have h := hb.2.2
    change (x.2 : ℝ) ≤ (3/4 : ℝ) at h
    rw [hx] at h
    norm_num at h

private def midTime : unitInterval := ⟨1/2, by constructor <;> norm_num⟩
private def midPoint : X := ((midTime,(Classical.choice (inferInstance : Nonempty P)).2),midTime)

private theorem fixedBand_roomAt (x : X)
    (hx : (x.1.1 : ℝ) ∈ Ioo (1/4 : ℝ) (3/4))
    (ht : (x.2 : ℝ) ∈ Ioo (1/4 : ℝ) (3/4)) :
    sidedFinal x ∈ interior sidedCore.imageTriad.carrier \ closure fixedBand := by
  constructor
  · have hO : IsOpen (abscissa ⁻¹' Ioo (0 : ℝ) 1) := isOpen_Ioo.preimage abscissa_cont
    have hsub : abscissa ⁻¹' Ioo 0 1 ⊆ sidedCore.imageTriad.carrier := by
      rw [show sidedCore.imageTriad.carrier = sidedCore.carrier from rfl,sidedCarrier_eq]
      exact preimage_mono Ioo_subset_Icc_self
    apply interior_maximal hsub hO
    change abscissa (sidedFinal x) ∈ Ioo (0 : ℝ) 1
    rw [abscissa_final]
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  · intro hl
    have hO : IsOpen (abscissa ⁻¹' Ioo (1/4) (3/4) ∩ sidedHeight ⁻¹' Ioo (1/4) (3/4)) :=
      (isOpen_Ioo.preimage abscissa_cont).inter (isOpen_Ioo.preimage sidedHeight_smooth.continuous)
    have hm : sidedFinal x ∈
        abscissa ⁻¹' Ioo (1/4) (3/4) ∩ sidedHeight ⁻¹' Ioo (1/4) (3/4) := by
      change abscissa (sidedFinal x) ∈ Ioo (1/4) (3/4) ∧ (x.2 : ℝ) ∈ Ioo (1/4) (3/4)
      rw [abscissa_final]
      exact ⟨hx,ht⟩
    obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp hl _ hO hm
    exact hy' ⟨Ioo_subset_Icc_self hy.1,Ioo_subset_Icc_self hy.2⟩

private theorem fixedBand_room :
    (interior sidedCore.imageTriad.carrier \ closure fixedBand).Nonempty :=
  ⟨sidedFinal midPoint,fixedBand_roomAt midPoint
    (by constructor <;> norm_num [midPoint,midTime])
    (by constructor <;> norm_num [midPoint,midTime])⟩

variable (sidedSide_tangent : ∀ x : W fullCap,
    x ∈ sidedCore.imageTriad.side \ (sidedCore.imageTriad.lower ∪ sidedCore.imageTriad.upper) →
    ∃ c : ℝ → W fullCap, ContMDiff 𝓘(ℝ,ℝ) fiveModel ∞ c ∧ c 0 = x ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ t, |t| < ε → c t ∈ sidedCore.imageTriad.side) ∧
      mfderiv 𝓘(ℝ,ℝ) fiveModel c 0 1 = sidedField x)

def sidedBoundary : BoundaryData sidedCore.imageTriad where
  base := sidedHeight
  smooth := sidedHeight_smooth
  N := fixedBand
  open_N := fixedBand_open
  faces_in := fixedBand_contains
  lower := by
    rintro _ ⟨x,h,rfl⟩
    change x.2 = 0 at h
    change (x.2 : ℝ) = 0
    rw [h]
    rfl
  upper := by
    rintro _ ⟨x,h,rfl⟩
    change x.2 = 1 at h
    change (x.2 : ℝ) = 1
    rw [h]
    rfl
  side := by
    intro x
    obtain ⟨p,rfl⟩ := sidedCore.sideHomeo.surjective x
    have e := congrArg Prod.snd (sidedCore.imageTriad_side_chart p (sidedCore.sideHomeo p).property)
    have e' : (sidedCore.imageTriad.side_chart (sidedCore.sideHomeo p)).2 = (show X from p.val).2 := e
    exact congrArg (fun t : unitInterval => (t : ℝ)) e'.symm
  regular := fun x _ => sided_regular x
  range := fun x _ => x.val.2.property
  Vref := sidedField
  Vref_smooth := toFiveField_smooth sidedNativeField sidedNativeField_smooth
  Vref_negative := fun x _ => by change dfV fiveModel sidedHeight sidedField x < 0; rw [sidedSlope]; norm_num
  side_tangent := sidedSide_tangent

/-- Fully rounded, genuinely sided, zero-handle test input. -/
def sidedRounded : RoundedInput sidedCore.imageTriad where
  piece := sidedCarrierPiece
  lowerCollar := sidedLowerCollar
  upperCollar := sidedUpperCollar
  sideCollar := sidedSideCollar
  side_nonempty := sidedCarrier_nonempty
  boundaryData := (sidedBoundary sidedSide_tangent)
  admissible :=
    { lower_nonempty := ⟨sidedFinal (midPoint.1,0),⟨(midPoint.1,0),rfl,rfl⟩⟩
      upper_nonempty := ⟨sidedFinal (midPoint.1,1),⟨(midPoint.1,1),rfl,rfl⟩⟩
      frontier_descent := fun x _ => by change dfV fiveModel sidedHeight sidedField x < 0; rw [sidedSlope]; norm_num
      closed_collar_descent := fun x _ => by change dfV fiveModel sidedHeight sidedField x < 0; rw [sidedSlope]; norm_num }
  seedRoom := fixedBand_room

private theorem sided_critical_empty :
    {x : W fullCap | x ∈ sidedCore.imageTriad.carrier ∧
      IsCriticalPointAt nativeModel sidedHeight x} = ∅ :=
  eq_empty_iff_forall_notMem.mpr (fun x h => sided_regular x h.2)

def sidedSeed : MorseState (sidedRounded sidedSide_tangent).boundaryData where
  f := sidedHeight
  smooth := sidedHeight_smooth
  fixed := fun _ _ => rfl
  range := (sidedBoundary sidedSide_tangent).range
  critical := sided_critical_empty ▸ finite_empty
  nondegenerate := fun x _ h => (sided_regular x h).elim
  critical_interior := fun x _ h => (sided_regular x h).elim
  support := ⟨∅, ⟨isCompact_empty,empty_subset _⟩,fun _ _ => rfl⟩
  V := sidedField
  V_smooth := (sidedBoundary sidedSide_tangent).Vref_smooth
  V_fixed := fun _ _ => rfl
  negative := fun x _ _ => by change dfV fiveModel sidedHeight sidedField x < 0; rw [sidedSlope]; norm_num
  chart := fun x _ h => (sided_regular x h).elim
  model := fun x _ h _ _ => (sided_regular x h).elim
  joint_support := ⟨∅,⟨isCompact_empty,empty_subset _⟩,fun _ _ => rfl,fun _ _ => rfl⟩

theorem sidedSeed_critical_empty : Crit (sidedSeed sidedSide_tangent) = ∅ := sided_critical_empty

private theorem sided_native_interior {x : W fullCap}
    (hx : sidedHeight x ∈ Ioo (0 : ℝ) 1) : nativeModel.IsInteriorPoint x := by
  change x ∈ nativeModel.interior (W fullCap)
  rw [← ModelWithCorners.compl_boundary]
  change x ∉ ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).boundary (W fullCap)
  rw [CappedBoundary.boundary_eq_ends fullCap]
  rintro (⟨y,rfl⟩ | ⟨y,rfl⟩)
  · exact lt_irrefl 0 hx.1
  · exact lt_irrefl 1 hx.2

/-- Actual disjoint same-level centres for the two successive Morse births. -/
theorem sidedReferencePair : ∃ x y : W fullCap,
    x ≠ y ∧ (sidedSeed sidedSide_tangent).f x = 1/2 ∧ (sidedSeed sidedSide_tangent).f y = 1/2 ∧
    nativeModel.IsInteriorPoint x ∧ nativeModel.IsInteriorPoint y ∧
    x ∈ interior sidedCore.imageTriad.carrier \ closure (sidedRounded sidedSide_tangent).boundaryData.N ∧
    y ∈ interior sidedCore.imageTriad.carrier \ closure (sidedRounded sidedSide_tangent).boundaryData.N := by
  let pt : unitInterval := ⟨5/8,by constructor <;> norm_num⟩
  let next : X := ((pt,midPoint.1.2),midPoint.2)
  refine ⟨sidedFinal midPoint,sidedFinal next,?_,rfl,rfl,
    sided_native_interior (by constructor <;> norm_num [sidedHeight,sidedFinal,fullLift,midPoint,next,midTime]),
    sided_native_interior (by constructor <;> norm_num [sidedHeight,sidedFinal,fullLift,midPoint,next,midTime]),
    fixedBand_roomAt _ ?_ ?_,fixedBand_roomAt _ ?_ ?_⟩
  · intro h
    have hh := congrArg (fun x : X => (x.1.1 : ℝ)) (sidedFinal_injective h)
    norm_num [midPoint,midTime,next,pt] at hh
  all_goals constructor <;> norm_num [midPoint,midTime,next,pt]

/-- An actual presentation whose opening parameters are native height. -/
def sidedPresentation : MorsePresentationR2 (sidedSeed sidedSide_tangent) where
  cut := fun p => (sided_regular p.val p.property.2).elim
  core := sidedCoreData

theorem sidedOpening : B3OpeningR3 (sidedPresentation sidedSide_tangent) :=
  ⟨sidedFinal_smooth,fun _ => rfl⟩

theorem sided_B3b : B3bTargetR3 (sidedPresentation sidedSide_tangent) :=
  ⟨(sidedOpening sidedSide_tangent),fun p => (sided_regular p.val p.property.2).elim⟩

theorem sided_bad_B3b : ¬ B3bTargetR3 (rescaledMorsePresentationR3 (sidedPresentation sidedSide_tangent)) :=
  fun h => rescaled_opening_fails_R3 (sidedPresentation sidedSide_tangent) (sidedOpening sidedSide_tangent) h.1

end Poincare4D.H2F.SidedCarrier
