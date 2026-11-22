import H1I3OriginalMarkedAnnulus

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3AttachingAnnulus
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle I3StrictLower I3SmoothMiddle I3NativePeriodic I3UpperSide I3AttachingCircle
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem puncturedShell_uniqueMDiff {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    UniqueMDiffOn 𝓘(ℝ,ℂ) (puncturedShell r) := by
  let Q := radialDomain (1-r)
  have hU := radialDomain_uniqueMDiff (sub_pos.mpr hr₁)
  have ha (u : Circle × ℝ) (hu : u ∈ Q) : u.2 < 1 := by
    have h := hu.2.2
    linarith
  have hx : unpolarLift '' Q = puncturedShell r := by
    ext z
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact unpolarLift_maps_strip hr hu
    · intro hz
      exact ⟨polar z,polar_maps_shell hz,unpolarLift_polar z⟩
  have hm (u : Circle × ℝ) (hu : u ∈ Q) :
      MDifferentiableAt radialModel 𝓘(ℝ,ℂ) unpolarLift u :=
    ((unpolarLift_smooth.contMDiffAt
      ((isOpen_lt continuous_snd continuous_const).mem_nhds (ha u hu))).mdifferentiableAt (by simp))
  rw [← hx]
  apply hU.image_denseRange (I' := 𝓘(ℝ,ℂ)) (fun u hu => (hm u hu).mdifferentiableWithinAt)
  intro u hu
  rw [mfderivWithin_eq_mfderiv (hU u hu) (hm u hu)]
  have he := polar_unpolarLift (ha u hu)
  exact (he ▸ unpolarLift_derivative_surjective (unpolarLift u) :
    Surjective (mfderiv radialModel 𝓘(ℝ,ℂ) unpolarLift u)).denseRange

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {s : Side} {p q : W U}
  {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)}
  {N : NeatFrontier U X} {L A : Path p q} {T : PreparedTipPair R m b N s L A}
  {D : EmbeddedLowerMiddle T}
  {E : FullLowerEmbedding D} {K : FullUpperEmbedding T}

/-- The same ambient read has rank two on the narrower closed shell used
by the admitted filling, including its new inner wall. -/
theorem OriginalMarkedAnnulus.smaller_shell (M : OriginalMarkedAnnulus E K)
    {v : ℝ} (hv : M.r ≤ v) (hv₁ : v < 1) :
    ContMDiffOn 𝓘(ℝ,ℂ) nativeModel ∞ M.read (puncturedShell v) ∧
    ∀ z ∈ puncturedShell v, Injective
      (mfderivWithin 𝓘(ℝ,ℂ) nativeModel M.read (puncturedShell v) z) := by
  have hs : puncturedShell v ⊆ puncturedShell M.r :=
    fun _ hz => ⟨hv.trans hz.1,hz.2⟩
  refine ⟨M.smooth.mono hs,?_⟩
  intro z hz
  rw [((M.smooth z (hs hz)).mdifferentiableWithinAt (by simp)).mfderivWithin_mono
    (puncturedShell_uniqueMDiff (M.r_pos.trans_le hv) hv₁ z hz) hs]
  exact M.rank z (hs hz)

end Poincare4D.H1.Handle.I3AttachingAnnulus
