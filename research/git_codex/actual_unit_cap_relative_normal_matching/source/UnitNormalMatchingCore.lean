import UnitNormalMatchingGeometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapRelativeNormalMatching
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion
open ActualUnitSourceComplementRetraction
open ActualSmoothNormalTrivialization ActualNormalQuotientBundle ActualImmersionNormalFrame
open ActualWhitneyBoundaryFraming ActualIntegerFramingObstruction ActualWhitneyCircle
open ActualRelativeNormalCoordinates ActualRelativeNormalMatching

/-- Actual new global coordinates, comparison extension via the real UNIT
source retraction, smooth relative GL2 and actual same-sigma integer data.
No lens room/retraction or successful comparison/matching is an input. -/
theorem unitCapRelativeNormalMatchingTarget_holds : unitCapRelativeNormalMatchingTarget := by
  intro X _ _ _ _ cap hc C0 oldHint c theta0 beta a U hU E m caller L sigmaNew
  let : ContractibleSpace UnitDisk :=
    (convex_closedBall (0 : ℂ) (1 : ℝ)).contractibleSpace ⟨0,by simp⟩
  obtain ⟨C1⟩ := actualSmoothNormalCoordinatesTarget_holds X L.capNew L.smooth UnitDisk
    (isCompact_closedBall (0 : ℂ) 1) L.immersion (capNew_interior L oldHint hU)
  let P := restrictedSource L
  let A0 := unchanged P
  let U0 := equalityRoom C0 C1
  let g := comparisonMatrix C0 C1
  have hAK : A0⊆UnitDisk := fun _ hz=>hz.1
  have hAU : A0⊆U0 := equalityRoom_contains C0 C1 A0 hAK
    (fun _ hz=>unchanged_actual_germ L hz)
  have hgs : ContMDiffOn IPlane 𝓘(ℝ,NormalMatrix) ∞ g U0 := comparisonMatrix_smooth C0 C1
  obtain ⟨f,hf,hfg,himage⟩ := actual_unit_source_comparison_extension P
    (restrictedSource_rectangle L) (restrictedSource_side L) NormalMatrix U0 g hgs.continuousOn hAU
  have hfi : ∀ z∈UnitDisk,Bijective (f z) := by
    intro z hz
    obtain ⟨y,hy,he⟩ := himage (mem_image_of_mem f hz)
    rw [←he]
    exact comparisonMatrix_bijective C0 C1 y (hAU hy)
  have hAclosed : IsClosed A0 := (actual_unit_source_unchanged_compact P
    (restrictedSource_rectangle L) (restrictedSource_side L)).isClosed
  obtain ⟨M,_hsmooth,hmatch,W0,hW0,hKW,hM,hInv⟩ :=
    smooth_relative_normal_matrix_on_compact UnitDisk A0 U0
      (isCompact_closedBall (0 : ℂ) 1) hAclosed (equalityRoom_open C0 C1)
      hAK hAU f g hf hgs hfg hfi
  obtain ⟨C',_hframe,hcoord⟩ := reframe_smooth_normal_coordinates C1 M W0 hW0 hKW hM hInv
  obtain ⟨J,_hJC,hJCcoord⟩ := integer_data_with_coordinates L.capNew L.smooth UnitDisk
    (Homeomorph.refl _) sigmaNew C'
  refine ⟨{ integer := J,unchanged_matching := ?_ }⟩
  intro z hz
  have hAz : (z : ℂ)∈A0 := ⟨z.property,hz⟩
  have he : cap z=L.capNew z := (unchanged_actual_germ L hAz).self_of_nhds.symm
  refine ⟨he,?_⟩
  intro v
  rw [hJCcoord,hcoord,hmatch hAz]
  simp only [diskTrivialization_restrict,globalTrivialization_apply,genuine_transport_eq_cast]
  exact (comparisonMatrix_coordinate C0 C1 (z : ℂ) (hAU hAz) v).symm
end Poincare4D.ActualUnitCapRelativeNormalMatching
#print axioms Poincare4D.ActualUnitCapRelativeNormalMatching.unitCapRelativeNormalMatchingTarget_holds
