import H1I3MarkedStripCompact

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3AttachingAnnulus
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle I3StrictLower I3SmoothMiddle I3NativePeriodic I3UpperSide I3AttachingCircle
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {s : Side} {p q : W U}
  {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)}
  {N : NeatFrontier U X} {L A : Path p q} {T : PreparedTipPair R m b N s L A}
  {D : EmbeddedLowerMiddle T}
  (E : FullLowerEmbedding D) (K : FullUpperEmbedding T)

/-- Each local strip is an embedding in its chart range at a common width.
The true positive cap depth is required only where the original circle lies on the side. -/
structure LocalMarkedStrip (width : ℝ) where
  angles : Set Circle
  angles_open : IsOpen angles
  read : Circle × ℝ → W U
  boundary : ∀ z ∈ angles, read (z,0) = diskBoundaryRead E K z
  smooth : ContMDiffOn radialModel nativeModel ∞ read (angles ×ˢ Icc 0 width)
  rank : ∀ z ∈ angles ×ˢ Icc 0 width, Injective
    (mfderivWithin radialModel nativeModel read (angles ×ˢ Icc 0 width) z)
  inj : InjOn read (angles ×ˢ Icc 0 width)
  interior : ∀ z ∈ angles ×ˢ Icc 0 width, 0 < z.2 → read z ∈ interiorStratum U
  inward : ∀ z ∈ angles, diskBoundaryRead E K z ∈ sideSet U s → ∃ a > 0,
    HasDerivWithinAt (fun t => sideDepth U s (read (z,t))) a (Icc 0 width) 0

/-- Genuine agreement in the original ambient manifold on each angular
overlap suffices. The angular windows may be chosen without a global coordinate. -/
theorem stripGerm_of_matched_local_strips_exact
    {ι : Type*} {width : ℝ} (hw : 0 < width) (B : ι → LocalMarkedStrip E K width)
    (cover : ∀ z : Circle, ∃ i, z ∈ (B i).angles)
    (overlap : ∀ i j (z : Circle × ℝ), z.1 ∈ (B i).angles → z.1 ∈ (B j).angles →
      z.2 ∈ Icc 0 width → (B i).read z = (B j).read z) :
    ∃ S : MarkedStripGerm E K, S.width = width ∧
      ∀ j, EqOn S.read (B j).read ((B j).angles ×ˢ Icc 0 width) := by
  let i (z : Circle) := (cover z).choose
  have hi (z : Circle) : z ∈ (B (i z)).angles := (cover z).choose_spec
  let f (z : Circle × ℝ) := (B (i z.1)).read z
  let Q := radialDomain width
  have hEq (j : ι) : EqOn f (B j).read ((B j).angles ×ˢ Icc 0 width) :=
    fun z hz => overlap (i z.1) j z (hi _) hz.1 hz.2
  refine ⟨⟨width,hw,f,?_,?_,?_,?_,?_,?_⟩,rfl,hEq⟩
  · intro z
    exact (B (i z)).boundary z (hi z)
  · intro z hz
    let j := i z.1
    let V := (B j).angles ×ˢ Icc 0 width
    have hzV : z ∈ V := ⟨hi z.1,hz.2⟩
    have hloc : V =ᶠ[𝓝 z] Q := by
      filter_upwards [((B j).angles_open.preimage continuous_fst).mem_nhds hzV.1] with w hw'
      exact propext ⟨fun h => ⟨mem_univ _,h.2⟩,fun h => ⟨hw',h.2⟩⟩
    exact (((B j).smooth z hzV).congr (hEq j) (hEq j hzV)).congr_set hloc
  · intro z hz
    let j := i z.1
    let V := (B j).angles ×ˢ Icc 0 width
    have hzV : z ∈ V := ⟨hi z.1,hz.2⟩
    have hloc : V =ᶠ[𝓝 z] Q := by
      filter_upwards [((B j).angles_open.preimage continuous_fst).mem_nhds hzV.1] with w hw'
      exact propext ⟨fun h => ⟨mem_univ _,h.2⟩,fun h => ⟨hw',h.2⟩⟩
    rw [← mfderivWithin_congr_set hloc,mfderivWithin_congr_of_mem (hEq j) hzV]
    exact (B j).rank z hzV
  · intro z
    let j := i z
    let O : Set (Circle × ℝ) := Prod.fst ⁻¹' (B j).angles
    refine ⟨O,(B j).angles_open.preimage continuous_fst,hi z,?_⟩
    intro x hx y hy he
    have hx' : x ∈ (B j).angles ×ˢ Icc 0 width := ⟨hx.1,hx.2.2⟩
    have hy' : y ∈ (B j).angles ×ˢ Icc 0 width := ⟨hy.1,hy.2.2⟩
    exact (B j).inj hx' hy' ((hEq j hx').symm.trans (he.trans (hEq j hy')))
  · intro z hz hp
    exact (B (i z.1)).interior z ⟨hi z.1,hz.2⟩ hp
  · intro z hz
    exact (B (i z)).inward z (hi z) hz

theorem stripGerm_of_matched_local_strips
    {ι : Type*} {width : ℝ} (hw : 0 < width) (B : ι → LocalMarkedStrip E K width)
    (cover : ∀ z : Circle, ∃ i, z ∈ (B i).angles)
    (overlap : ∀ i j (z : Circle × ℝ), z.1 ∈ (B i).angles → z.1 ∈ (B j).angles →
      z.2 ∈ Icc 0 width → (B i).read z = (B j).read z) :
    Nonempty (MarkedStripGerm E K) :=
  ⟨(stripGerm_of_matched_local_strips_exact E K hw B cover overlap).choose⟩

end Poincare4D.H1.Handle.I3AttachingAnnulus
