import PhysicalSplitTrack
import ActualBarrierFieldTrace
import ActualRadialExteriorFlow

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

/-- The literal split recombination, as its genuine continuous linear map.
Same coordinate formula as the library's ModelField.recombineL. -/
def trackRecombineL {n k : ℕ} (hk : k≤n) :
    (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n-k))) →L[ℝ] MorseModel n :=
  ContinuousLinearMap.pi fun i : Fin n =>
    if h : i.val<k then
      (EuclideanSpace.proj (⟨i.val,h⟩ : Fin k)).comp (ContinuousLinearMap.fst ℝ _ _)
    else
      (EuclideanSpace.proj (⟨i.val-k,by have := i.isLt;omega⟩ : Fin (n-k))).comp
        (ContinuousLinearMap.snd ℝ _ _)

theorem trackRecombineL_apply {n k : ℕ} (hk : k≤n) (p : SplitModel hk) :
    trackRecombineL hk p=splitRecombine hk p := by
  ext i
  by_cases h : i.val<k <;> simp [trackRecombineL,splitRecombine,recombine,h]

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ} {c : ℝ}

def physicalModelTrack (Dq : MorseChart 5 2 two_le_five c fiveModel g) (η : ℝ)
    (x : incomingActualRegion Dq η) (t : ℝ) : MorseModel 5 :=
  splitRecombine two_le_five (physicalSplitTrack
    (splitCoordinates two_le_five (Dq.χ.symm x.val.val)) t)

def physicalChartTrack (Dq : MorseChart 5 2 two_le_five c fiveModel g) (η : ℝ)
    (x : incomingActualRegion Dq η) (t : ℝ) : CappedCylinder (U:Set P) :=
  Dq.χ (physicalModelTrack Dq η x t)

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
theorem physicalChartTrack_eq_normalized
    (Dq : MorseChart 5 2 two_le_five c fiveModel g) (η : ℝ)
    (x : incomingActualRegion Dq η) (t : ℝ) :
    physicalChartTrack Dq η x t =
      actualChartCrossingTrack Dq η x (t/(3*handleHeight Dq/2)) := by
  unfold physicalChartTrack physicalModelTrack actualChartCrossingTrack
  rw [physicalSplitTrack_eq_normalized (attachingHeight_pos Dq)]

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
theorem physicalChartTrack_zero
    (Dq : MorseChart 5 2 two_le_five c fiveModel g) (η : ℝ)
    (x : incomingActualRegion Dq η) : physicalChartTrack Dq η x 0=x.val.val := by
  rw [physicalChartTrack_eq_normalized,zero_div,actualChartCrossingTrack_zero]

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
theorem physicalChartTrack_endpoint
    (Dq : MorseChart 5 2 two_le_five c fiveModel g) (η : ℝ)
    (x : incomingActualRegion Dq η) :
    physicalChartTrack Dq η x (3*handleHeight Dq/2) =
      (actualMorseComplementHomeomorph Dq η x).val.val := by
  have hh := attachingHeight_pos Dq
  rw [physicalChartTrack_eq_normalized,div_self (by positivity : 3*handleHeight Dq/2≠0),
    actualChartCrossingTrack_one]

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
theorem physicalModelTrack_mem_shell
    (Dq : MorseChart 5 2 two_le_five c fiveModel g) (η : ℝ)
    (x : incomingActualRegion Dq η) {t : ℝ} (ht : t∈Icc (0:ℝ) (3*handleHeight Dq/2)) :
    physicalModelTrack Dq η x t∈modelShell Dq := by
  have hτ := physical_time_normalized_mem (attachingHeight_pos Dq) ht
  have hn := splitCrossingTrack_total_norm_sq (attachingHeight_pos Dq) x.property.2 hτ
  have ha := splitCrossingTrack_avoids_axes (attachingHeight_pos Dq) x.property.2 hτ
  rw [←physicalSplitTrack_eq_normalized (attachingHeight_pos Dq)] at hn ha
  refine ⟨?_,?_,?_⟩
  · rw [physicalModelTrack,morseNorm_splitRecombine_sq,hn]
    exact x.property.2.2.2
  · simpa only [physicalModelTrack,splitCoordinates_recombine] using ha.1
  · simpa only [physicalModelTrack,splitCoordinates_recombine] using ha.2

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
theorem hasDerivAt_physicalModelTrack
    (Dq : MorseChart 5 2 two_le_five c fiveModel g) (η : ℝ)
    (x : incomingActualRegion Dq η) {t : ℝ} (ht : t∈Icc (0:ℝ) (3*handleHeight Dq/2)) :
    HasDerivAt (physicalModelTrack Dq η x)
      (modelRadialField two_le_five (physicalModelTrack Dq η x t)) t := by
  have hd := (trackRecombineL two_le_five).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_physicalSplitTrack (attachingHeight_pos Dq) x.property.2 ht)
  have heq : physicalModelTrack Dq η x = (trackRecombineL two_le_five) ∘
      physicalSplitTrack (splitCoordinates two_le_five (Dq.χ.symm x.val.val)) := by
    funext t
    rw [Function.comp_apply,trackRecombineL_apply]
    rfl
  rw [heq]
  convert hd using 1
  rw [trackRecombineL_apply]
  simp only [modelRadialField,Function.comp_apply,trackRecombineL_apply,splitCoordinates_recombine]

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
theorem physicalChartTrack_value
    (Dq : MorseChart 5 2 two_le_five c fiveModel g) (η : ℝ)
    (x : incomingActualRegion Dq η) {t : ℝ} (ht : t∈Icc (0:ℝ) (3*handleHeight Dq/2)) :
    g (physicalChartTrack Dq η x t)=c-handleHeight Dq+t := by
  rw [physicalChartTrack_eq_normalized,
    actualChartCrossingTrack_value Dq η x (physical_time_normalized_mem (attachingHeight_pos Dq) ht)]
  have he : 3*handleHeight Dq*(t/(3*handleHeight Dq/2))/2=t := by
    field_simp [(attachingHeight_pos Dq).ne']
  rw [he]

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
theorem physicalChartTrack_mem_barrier
    (Dq : MorseChart 5 2 two_le_five c fiveModel g) (η : ℝ) {ρ : ℝ}
    (x : incomingActualRegion Dq η)
    (hx : morseNorm 5 (Dq.χ.symm x.val.val)=barrierRadius Dq ρ)
    {t : ℝ} (ht : t∈Icc (0:ℝ) (3*handleHeight Dq/2)) :
    physicalChartTrack Dq η x t∈barrierSphereTrace Dq ρ := by
  have hn := splitCrossingTrack_total_norm_sq (attachingHeight_pos Dq) x.property.2
    (physical_time_normalized_mem (attachingHeight_pos Dq) ht)
  rw [←physicalSplitTrack_eq_normalized (attachingHeight_pos Dq)] at hn
  have hs : morseNorm 5 (physicalModelTrack Dq η x t)^2=(barrierRadius Dq ρ)^2 := by
    rw [physicalModelTrack,morseNorm_splitRecombine_sq,hn]
    change ‖negPart two_le_five (Dq.χ.symm x.val.val)‖^2+
      ‖posPart two_le_five (Dq.χ.symm x.val.val)‖^2=(barrierRadius Dq ρ)^2
    rw [←morseNorm_sq_eq_negPart_add_posPart two_le_five,hx]
  refine ⟨⟨physicalModelTrack Dq η x t,?_,rfl⟩,?_⟩
  · change morseNorm 5 (physicalModelTrack Dq η x t)=barrierRadius Dq ρ
    have hnorm : 0≤morseNorm 5 (physicalModelTrack Dq η x t) := norm_nonneg _
    nlinarith [barrierRadius_pos Dq ρ]
  · change g (physicalChartTrack Dq η x t)∈Icc (c-handleHeight Dq) (c+handleHeight Dq/2)
    rw [physicalChartTrack_value Dq η x ht]
    constructor <;> linarith [ht.1,ht.2]

end Poincare4D.ActualRadialBoundaryTrackAgreement
