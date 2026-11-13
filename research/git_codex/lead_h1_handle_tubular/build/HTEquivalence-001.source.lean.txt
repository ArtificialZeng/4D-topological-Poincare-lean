import HTProjection

/-! The remaining singleton geometry is equivalent to frozen HA0b, rather
than an unrecorded strengthening of its hypotheses. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Extract one actual tube; its support in `O` follows from `C.sub`. -/
def ht_tubeAt {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
    {S : Fin j → HandleSiteR2 X N .attach} {O : Set (W U)}
    {C : CollarData X N S O} (T : TubeData X N S O C) (i : Fin j) :
    HTLocalTube (S i) O where
  tube := T.tube i
  smooth := T.smooth i
  isOpen_image := T.isOpen_image i
  inv := T.inv i
  inv_smooth := T.inv_smooth i
  left_inv := T.left_inv i
  core := T.core i
  face := T.face i
  off_face := T.off_face i
  in_V := (T.in_G i).trans C.sub
  adapted := T.adapted i

theorem ht_oneCoreTubularTarget_of_handleTubularTarget (h : handleTubularTarget U) :
    ht_oneCoreTubularTarget U := by
  intro X N S V C
  have hd : Pairwise (fun i i' : Fin 1 =>
      Disjoint ((fun _ : Fin 1 => S) i).disk ((fun _ : Fin 1 => S) i').disk) := by
    intro i i' hne
    exact (hne (Subsingleton.elim i i')).elim
  obtain ⟨T⟩ := h X N 1 (fun _ : Fin 1 => S) hd V C
  exact ⟨ht_tubeAt T 0⟩

/-- Exact equivalence. The proof does not discharge the one-core geometry. -/
theorem handleTubularTarget_iff_oneCore :
    handleTubularTarget U ↔ ht_oneCoreTubularTarget U :=
  ⟨ht_oneCoreTubularTarget_of_handleTubularTarget, handleTubularTarget_of_oneCore⟩

end Poincare4D.H1.Handle
