import OriginalCurvePairs
import ActualCurveBump
import DifferentialGeometry.Topology.Compactness.FiniteRefinement

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFiniteProtectedCurveAvoidance
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open ActualProtectedCurveAvoidance CoreReembedding.WhitneyGeneralPosition
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- An actual chart/bump/compact-buffer packet for one original curve pair.
Its curve image and disk projection BOTH lie in the same compact source buffer. -/
structure CurveCoverData (d : ℂ → X) (c : ℝ → ℂ) (U : Set ℂ) (q : CurvePair) where
  chart : PartialDiffeomorph JFour ICoord X Ambient ∞
  bump : ℂ → ℝ
  buffer : Set CurvePair
  core : Set CurvePair
  sourceBuffer : Set ℂ
  smooth : ContDiff ℝ ∞ bump
  compact_support : HasCompactSupport bump
  bounds : ∀ z,bump z∈Icc (0:ℝ) 1
  support_permitted : tsupport bump⊆U
  compact_source : IsCompact sourceBuffer
  support_buffer : tsupport bump⊆sourceBuffer
  source_safe : MapsTo d sourceBuffer chart.source
  open_buffer : IsOpen buffer
  compact_core : IsCompact core
  center_core : q∈interior core
  core_buffer : core⊆buffer
  curve_buffer : MapsTo (fun p : CurvePair=>c p.1) buffer sourceBuffer
  disk_buffer : MapsTo Prod.snd buffer sourceBuffer
  plateau : ∀ p∈buffer,bump (c p.1)=0 ∧ bump p.2=1

theorem exists_curve_cover_data
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d)
    (c : ℝ → ℂ) (hc : Continuous c) (S U : Set ℂ) (hU : IsOpen U)
    (hint : ∀ z∈S,JFour.IsInteriorPoint (d z))
    (hcurve : MapsTo c (Icc (0:ℝ) 1) (S \ U)) (hprotected : InjOn d (S \ U))
    (q : CurvePair) (hq : q∈originalCurvePairs d c S) :
    Nonempty (CurveCoverData d c U q) := by
  have hct := hcurve hq.1.1
  have hmove := original_curve_pair_movable d c S U hcurve hprotected q hq
  obtain ⟨ρ,T,W,B⟩ := exists_actual_curve_bump_region d hd c hc U hU q.1 q.2
    hmove hct.2 hq.2.2.2.2 (hint _ hct.1)
  let e := nativeInteriorChart (d (c q.1))
  obtain ⟨V,hVo,hqV,hVW,hVc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x:=q)) B.open_pairs (singleton_subset_iff.mpr B.pair_center)
  let C : Set ℂ := (tsupport ρ ∪ (fun p : CurvePair=>c p.1) '' closure V) ∪
    Prod.snd '' closure V
  have hC : IsCompact C := (B.compact.union (hVc.image (hc.comp continuous_fst))).union
    (hVc.image continuous_snd)
  have hCsafe : MapsTo d C e.source := by
    intro z hz
    rcases hz with (hz|⟨p,hp,rfl⟩)|⟨p,hp,rfl⟩
    · exact (B.support hz).2
    · exact (B.local_data p (hVW hp)).2.2.1
    · exact (B.local_data p (hVW hp)).2.2.2
  obtain ⟨V',hV'o,hqV',hV'V,hV'c⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x:=q)) hVo (singleton_subset_iff.mpr (hqV (mem_singleton q)))
  refine ⟨{
    chart := e, bump := ρ,buffer := V,core := closure V',sourceBuffer := C,
    smooth := B.smooth,compact_support := B.compact,bounds := B.bounds,
    support_permitted := fun z hz=>(B.support hz).1,
    compact_source := hC,support_buffer := fun _ hz=>Or.inl (Or.inl hz),
    source_safe := hCsafe,open_buffer := hVo,compact_core := hV'c,
    center_core := mem_interior.mpr ⟨V',subset_closure,hV'o,hqV' (mem_singleton q)⟩,
    core_buffer := hV'V,
    curve_buffer := fun p hp=>Or.inl (Or.inr ⟨p,subset_closure hp,rfl⟩),
    disk_buffer := fun p hp=>Or.inr ⟨p,subset_closure hp,rfl⟩,
    plateau := fun p hp=>⟨B.curve_zero _ (B.local_data p (hVW (subset_closure hp))).1,
      (B.local_data p (hVW (subset_closure hp))).2.1⟩ }⟩

end Poincare4D.ActualFiniteProtectedCurveAvoidance
