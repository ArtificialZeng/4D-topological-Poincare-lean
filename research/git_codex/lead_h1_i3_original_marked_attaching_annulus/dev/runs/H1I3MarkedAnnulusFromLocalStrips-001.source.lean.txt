import H1I3OriginalMarkedAnnulus
import H1I3MatchedLocalStrips

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3AttachingAnnulus
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle I3StrictLower I3SmoothMiddle I3NativePeriodic I3UpperSide I3AttachingCircle
open I3Collar
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {s : Side} {p q : W U}
  {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)}
  {N : NeatFrontier U X} {L A : Path p q} {T : PreparedTipPair R m b N s L A}
  {D : EmbeddedLowerMiddle T}
  (E : FullLowerEmbedding D) (K : FullUpperEmbedding T)

/-- The compact original annulus retains the full radial reads of the
supplied compatible local strips, including both original tip strips when included. -/
theorem original_annulus_of_matched_local_strips
    {ι : Type*} {width : ℝ} (hw : 0 < width) (B : ι → LocalMarkedStrip E K width)
    (cover : ∀ z : Circle, ∃ i, z ∈ (B i).angles)
    (overlap : ∀ i j (z : Circle × ℝ), z.1 ∈ (B i).angles → z.1 ∈ (B j).angles →
      z.2 ∈ Icc 0 width → (B i).read z = (B j).read z) :
    ∃ M : OriginalMarkedAnnulus E K, 1-M.r ≤ width ∧
      ∀ i (z : CollarAnnulus M.r), (polar (annulusPuncture M.r_pos z)).1 ∈ (B i).angles →
        M.collar z = (B i).read (polar (annulusPuncture M.r_pos z)) := by
  obtain ⟨S,hs,hread⟩ := stripGerm_of_matched_local_strips_exact E K hw B cover overlap
  obtain ⟨M,hm,hM⟩ := S.original_annulus_exact E K
  have hWidth : 1-M.r ≤ width := hs ▸ hm
  refine ⟨M,hWidth,?_⟩
  intro i z hz
  have hp : annulusPuncture M.r_pos z ∈ puncturedShell M.r := z.property
  have hRad := (polar_maps_shell hp).2
  exact (hM z).trans (hread i ⟨hz,hRad.1,hRad.2.trans hWidth⟩)

end Poincare4D.H1.Handle.I3AttachingAnnulus
