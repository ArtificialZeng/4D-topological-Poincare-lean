import HA1Mixed
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

/-- On a boundaryless source the physical height is stationary at either physical side. -/
theorem height_derivative_zero_at_physical_side {k : ℕ} {f : Disk k → W U}
    (hf : ContMDiff 𝓘(ℝ, Disk k) nativeModel ∞ f) {x : Disk k} {s : Side}
    (hx : f x ∈ sideSet U s) (v : Disk k) :
    mfderiv nativeModel 𝓘(ℝ) (haHeight U) (f x)
      (mfderiv 𝓘(ℝ, Disk k) nativeModel f x v) = 0 := by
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
  calc
    _ = mfderiv 𝓘(ℝ, Disk k) 𝓘(ℝ) (haHeight U ∘ f) x v :=
      (DFunLike.congr_fun hc v).symm
    _ = 0 := by
      rw [mfderiv_eq_fderiv, he]
      rfl

theorem smooth_core_tangent_to_physical_side {k : ℕ} {f : Disk k → W U}
    (hf : ContMDiff 𝓘(ℝ, Disk k) nativeModel ∞ f) {x : Disk k} {s : Side}
    (hx : f x ∈ sideSet U s) (v : Disk k) :
    ¬ NotTangent s (mfderiv 𝓘(ℝ, Disk k) nativeModel f x v) (f x) := by
  have hv := height_derivative_zero_at_physical_side hf hx v
  cases s with
  | bottom =>
    obtain ⟨p, hp⟩ := hx
    intro h
    exact h p hp (ha_bottom_range p (f x) hp _ hv)
  | top =>
    obtain ⟨p, hp⟩ := hx
    intro h
    exact h p hp (ha_top_range p (f x) hp _ hv)

/-- The global smoothness and the face-transversality fields of a mixed R2 site conflict. -/
theorem mixed_handleSiteR2_impossible {X : Set (W U)} {N : NeatFrontier U X}
    {mode : Mode} (S : HandleSiteR2 X N mode) (s : Side) :
    S.placement ≠ .mixed s := by
  intro hs
  have hstr := S.in_stratum
  have htrans := S.face_transverse
  rw [hs] at hstr htrans
  change _ ∧ S.core '' coreFace (.mixed s) S.k ⊆ sideSet U s at hstr
  have hzero : (0 : Disk S.k) ∈ coreFace (.mixed s) S.k := by
    simp [coreFace, fc]
  have hside : S.core 0 ∈ sideSet U s := hstr.2 ⟨0, hzero, rfl⟩
  exact smooth_core_tangent_to_physical_side S.smooth hside _
    (htrans 0 hzero (Nat.zero_lt_of_lt S.one_le))

end Poincare4D.H1.Handle.I3C
