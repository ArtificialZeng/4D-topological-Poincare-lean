import I5XSeparateDisks

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Equality on the boundary and immersion of the filling forbid a stalled derivative
on any regular parametrized boundary arc. -/
theorem boundary_fill_arc_derivative_ne_zero {B X : Set (W U)} {N : NeatFrontier U X}
    (C : I5C.EmbeddedFrontierCircle X B) (D : I5C.BoundaryTransverseDisk X N B)
    (h : EqOn D.map C.map (sphere 0 1))
    (η : ℝ → Disk 2) (hη : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, Disk 2) η 0)
    (hs : ∀ t, η t ∈ sphere 0 1)
    (hd : mfderiv 𝓘(ℝ) 𝓘(ℝ, Disk 2) η 0 ≠ 0) :
    mfderiv 𝓘(ℝ) nativeModel (C.map ∘ η) 0 ≠ 0 := by
  have heq : C.map ∘ η = D.map ∘ η := funext (fun t => (h (hs t)).symm)
  rw [heq, mfderiv_comp 0 (D.smooth.mdifferentiableAt (by simp)) hη]
  intro hzero
  apply hd
  apply ContinuousLinearMap.ext
  intro v
  have hinj := D.immersion (η 0) (sphere_subset_closedBall (hs 0))
  apply hinj
  have hv := DFunLike.congr_fun hzero v
  change (mfderiv 𝓘(ℝ, Disk 2) nativeModel D.map (η 0))
    (mfderiv 𝓘(ℝ) 𝓘(ℝ, Disk 2) η 0 v) = 0 at hv
  simpa only [zero_apply, map_zero] using hv

theorem not_smoothEmbeddedDisksLeaf_of_singular_boundary_arc {B X : Set (W U)}
    (hB : IsOpen B) (N : NeatFrontier U X) (C : I5C.EmbeddedFrontierCircle X B)
    (hNull : ∃ F : (C.loop.map continuous_subtype_val).Homotopy (Path.refl C.base.val),
      ∀ z, F z ∈ B)
    (η : ℝ → Disk 2) (hη : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, Disk 2) η 0)
    (hs : ∀ t, η t ∈ sphere 0 1)
    (hd : mfderiv 𝓘(ℝ) 𝓘(ℝ, Disk 2) η 0 ≠ 0)
    (hzero : mfderiv 𝓘(ℝ) nativeModel (C.map ∘ η) 0 = 0) :
    ¬ I5C.SmoothEmbeddedDisksLeaf U := by
  intro hFill
  have hdisj : Pairwise (fun _ _ : Fin 1 =>
      Disjoint (C.map '' sphere 0 1) (C.map '' sphere 0 1)) :=
    fun _ _ h => (h (Subsingleton.elim _ _)).elim
  obtain ⟨D, _, hEq⟩ := hFill X N (neat_isClosed N) B hB 1 (fun _ => C) hdisj (fun _ => hNull)
  exact (boundary_fill_arc_derivative_ne_zero C (D 0) (hEq 0) η hη hs hd) hzero

end Poincare4D.H1.Handle.I5X
