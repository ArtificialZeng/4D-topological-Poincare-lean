import I3CPaired
import I3CMixedObstruction

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3DiskSource
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

/-- A two-sided smooth source has zero height differential at a cap point. -/
theorem smooth_plane_tangent_to_physical_side {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f : V → W U} (hf : ContMDiff 𝓘(ℝ, V) nativeModel ∞ f)
    {x : V} {s : Side} (hx : f x ∈ sideSet U s) (v : V) :
    ¬ NotTangent s (mfderiv 𝓘(ℝ, V) nativeModel f x v) (f x) := by
  have he : fderiv ℝ (haHeight U ∘ f) x = 0 := by
    cases s with
    | bottom =>
      obtain ⟨p, hp⟩ := hx
      have h0 : haHeight U (f x) = 0 := by rw [← hp]; rfl
      have hmin : IsLocalMin (haHeight U ∘ f) x :=
        Filter.Eventually.of_forall (fun y => show haHeight U (f x) ≤ haHeight U (f y) from
          h0.symm ▸ (f y).val.2.property.1)
      exact hmin.fderiv_eq_zero
    | top =>
      obtain ⟨p, hp⟩ := hx
      have h1 : haHeight U (f x) = 1 := by rw [← hp]; rfl
      have hmax : IsLocalMax (haHeight U ∘ f) x :=
        Filter.Eventually.of_forall (fun y => show haHeight U (f y) ≤ haHeight U (f x) from
          h1.symm ▸ (f y).val.2.property.2)
      exact hmax.fderiv_eq_zero
  have hc := mfderiv_comp x
    ((haHeight_smooth (U := U)).mdifferentiableAt (by simp) (x := f x))
    (hf.mdifferentiableAt (by simp) (x := x))
  have hv : mfderiv nativeModel 𝓘(ℝ) (haHeight U) (f x)
      (mfderiv 𝓘(ℝ, V) nativeModel f x v) = 0 := by
    calc
      _ = mfderiv 𝓘(ℝ, V) 𝓘(ℝ) (haHeight U ∘ f) x v := (DFunLike.congr_fun hc v).symm
      _ = 0 := by rw [mfderiv_eq_fderiv, he]; rfl
  cases s with
  | bottom =>
    obtain ⟨p, hp⟩ := hx
    intro h
    exact h p hp (ha_bottom_range p (f x) hp _ hv)
  | top =>
    obtain ⟨p, hp⟩ := hx
    intro h
    exact h p hp (ha_top_range p (f x) hp _ hv)

/-- The positive-size paired family cannot give the stated two-sided inward jet. -/
theorem paired_smoothDiskFamily_isEmpty {R : OriginalRealization U} {m b k : ℕ}
    {X : Set (W U)} {N : NeatFrontier U X} (hk : 0 < k)
    (s : Fin k → Side) (p q : Fin k → W U) (L : ∀ i, Path (p i) (q i)) :
    IsEmpty (I3A.SmoothDiskFamily R m b X N s p q L) := by
  refine ⟨fun F => ?_⟩
  let i : Fin k := ⟨0,hk⟩
  let t : unitInterval := 0
  let z : ℂ := upperSemicircle t
  have hz : z ∈ I3A.upperSemicircleSet := by
    have h : upperSemicircle t ∈ range upperSemicircle := mem_range_self _
    rw [range_upperSemicircle] at h
    exact h
  have hs : F.read i z ∈ sideSet U (s i) := by
    rw [show z = (upperSemicircle t : ℂ) from rfl, F.upper_bdy i t]
    exact (F.upper_in_side i _).1
  exact smooth_plane_tangent_to_physical_side (F.smooth i) hs (-z) (F.upper_transverse i z hz)

theorem paired_transverseDiskFamily_isEmpty {R : OriginalRealization U} {m b k : ℕ}
    {X : Set (W U)} {N : NeatFrontier U X} (hk : 0 < k)
    (s : Fin k → Side) (p q : Fin k → W U) (L : ∀ i, Path (p i) (q i)) :
    IsEmpty (I3A.TransverseDiskFamily R m b X N s p q L) :=
  ⟨fun F => (paired_smoothDiskFamily_isEmpty hk s p q L).false F.toSmoothDiskFamily⟩

end Poincare4D.H1.Handle.I3C
