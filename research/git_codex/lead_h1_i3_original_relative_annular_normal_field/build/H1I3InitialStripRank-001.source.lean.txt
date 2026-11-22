import H1I3OriginalMarkedNormalField
import H1I3OriginalMarkedAnnulusFilling

noncomputable section
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3RelativeNormal
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle I3StrictLower I3SmoothMiddle I3NativePeriodic I3UpperSide I3AttachingCircle
open I3AttachingAnnulus I3Collar
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem injective_of_transverse_radial_column
    {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : V × ℝ →L[ℝ] E) (A : V →L[ℝ] E) (hA : Injective A)
    (v : E) (hv : v ∉ LinearMap.range A.toLinearMap)
    (h₁ : ∀ x, D (x,0) = A x) (h₂ : D (0,1) = v) : Injective D := by
  have h (x : V) (r : ℝ) : D (x,r) = A x + r • v := by
    have he : (x,r) = ((x,0) : V × ℝ) + r • ((0,1) : V × ℝ) := by ext <;> simp
    rw [he,map_add,map_smul,h₁,h₂]
  apply (injective_iff_map_eq_zero D).mpr
  rintro ⟨x,r⟩ hz
  rw [h] at hz
  by_cases hr : r = 0
  · subst r
    have he : A x = 0 := by simpa using hz
    exact Prod.ext (hA (he.trans (map_zero A).symm)) rfl
  have hs : r • v = -(A x) := eq_neg_of_add_eq_zero_right hz
  apply (hv ?_).elim
  refine ⟨(-r⁻¹) • x,?_⟩
  change A ((-r⁻¹) • x) = v
  have he := congrArg (fun y : E => r⁻¹ • y) hs
  simpa only [map_smul,map_neg,smul_smul,inv_mul_cancel₀ hr,one_smul,smul_neg,neg_smul] using he.symm

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {s : Side} {p q : W U}
  {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)}
  {N : NeatFrontier U X} {L A : Path p q} {T : PreparedTipPair R m b N s L A}
  {D : EmbeddedLowerMiddle T} {E : FullLowerEmbedding D} {K : FullUpperEmbedding T}

/-- A single smooth read with the prescribed two initial derivative columns
has rank two on the actual entire marked outer boundary. -/
theorem OriginalMarkedNormalField.initial_strip_rank (S : OriginalMarkedNormalField E K)
    {r : ℝ} (read : Circle × ℝ → W U) (z : Circle)
    (h₁ : ∀ x : TangentSpace (𝓡 1) z, mfderivWithin radialModel nativeModel read
      (radialDomain r) (z,0) (x,0) = mfderiv (𝓡 1) nativeModel (diskBoundaryRead E K) z x)
    (h₂ : mfderivWithin radialModel nativeModel read (radialDomain r) (z,0) (0,1) = (S.field z).2) :
    Injective (mfderivWithin radialModel nativeModel read (radialDomain r) (z,0)) :=
  injective_of_transverse_radial_column _ _ (diskBoundaryRead_derivative_injective E K z)
    _ (S.normal z) h₁ h₂

end Poincare4D.H1.Handle.I3RelativeNormal
