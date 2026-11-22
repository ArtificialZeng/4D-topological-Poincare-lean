import I5XPlanarSmoothing

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Topology TopologicalSpace Metric
open scoped ContDiff Manifold

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

def contourLevel (g : Disk 2 → ℝ) : Set (Disk 2) :=
  ball 0 1 ∩ g ⁻¹' {0}

/-- Only the closed carrier of a contour is needed. An exterior zero-free collar and
the sign of the radial derivative will be derived from regularity. -/
def innermostContourLeaf : Prop :=
  ∀ (g : Disk 2 → ℝ), ContDiff ℝ ∞ g → IsCompact (contourLevel g) →
    (contourLevel g).Nonempty → (∀ z ∈ contourLevel g, fderiv ℝ g z ≠ 0) →
    ∃ e : Disk 2 → Disk 2, ContDiff ℝ ∞ e ∧
      InjOn e (closedBall 0 1) ∧
      (∀ z ∈ closedBall 0 1, Function.Injective (fderiv ℝ e z)) ∧
      e '' closedBall 0 1 ⊆ ball 0 1 ∧
      e '' sphere 0 1 ⊆ contourLevel g ∧ Disjoint (e '' ball 0 1) (contourLevel g)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem contourLevel_paired_eq {B X : Set (W U)} {N : NeatFrontier U X}
    (D : I5C.TransverseInteriorDisk X N B) :
    contourLevel (fun z => N.ρ (D.map z) - N.c) = I5C.interiorMeet X D := by
  rw [I5C.interiorMeet, neat_frontier_eq N]
  ext z
  simp [contourLevel, sub_eq_zero]

/-- Producer for the literal planar input of a trade. -/
theorem paired_contour_input {B X : Set (W U)} {N : NeatFrontier U X}
    (D : I5C.TransverseInteriorDisk X N B) (hL : (I5C.interiorMeet X D).Nonempty) :
    let g : Disk 2 → ℝ := fun z => N.ρ (D.map z) - N.c
    ContDiff ℝ ∞ g ∧ IsCompact (contourLevel g) ∧
      (contourLevel g).Nonempty ∧ (∀ z ∈ contourLevel g, fderiv ℝ g z ≠ 0) := by
  let f : Disk 2 → ℝ := N.ρ ∘ D.map
  have hf : ContDiff ℝ ∞ f := (N.smooth.comp D.smooth).contDiff
  dsimp only
  rw [contourLevel_paired_eq D]
  refine ⟨hf.sub contDiff_const, I5C.interiorMeet_isCompact D, hL, ?_⟩
  intro z hz
  have hderiv := ((hf.differentiable (by simp) z).hasFDerivAt.sub_const N.c).fderiv
  change fderiv ℝ (fun x => f x - N.c) z ≠ 0
  rw [hderiv]
  exact D.transverse_level z (ball_subset_closedBall hz.1) hz.2

end Poincare4D.H1.Handle.I5X
