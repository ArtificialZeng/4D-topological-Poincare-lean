import H2KMarkFitZero

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem joint_first_pos_of_index_pos (O : AnchoredOutput seed) {i : ℕ} (hi : 0 < i) :
    0 < (canonicalWindows O).first i := by
  rw [← first_zero_of_e1R2 (canonical_selection O)]
  exact e1_first_strict (canonical_selection O).1 hi

/-- The proposed certificate at zero is itself inhabited. It keeps the
accepted geometry's single resident component and all other fitted data. -/
theorem zero_fit_admits_no_extra (O : AnchoredOutput seed) :
    ∃ D : SharpFittedPatches (canonicalWindows O) 0,
      D.bottomExtra = none ∧ D.b = (designedFit O 0).b := by
  let w := canonicalWindows O
  let D := designedFit O 0
  let A := D.bottomResident
  have he : A.carrier ⊆ D.yAway := by
    rw [D.bottom_eq]
    exact subset_union_left
  have hf : w.first 0 = 0 := first_zero_of_e1R2 (canonical_selection O)
  have hA (p : P ⊕ U) (hp : p ∈ A.carrier) :
      foot U p ∈ interior (tail w (w.first 0)) \ tail w (w.middle 0) := by
    have hc := D.lower_clear p (he hp)
    rcases hc with h | h
    · exact h
    · exfalso
      apply h
      rw [hf]
      change foot U p ∈ O.ends.raw.tail 0
      rw [O.ends.raw.zero]
      trivial
  let D' : SharpFittedPatches w 0 :=
    { D with
      yAway := A.carrier
      yAway_compact := A.compact
      yAway_resident := by
        have hh := hA A.centre (interior_subset A.centre_in)
        exact ⟨A.centre,A.centre_in,interior_subset hh.1,fun h => hh.2 (interior_subset h)⟩
      yAway_extends := fun h => False.elim ((Nat.ne_of_gt h) hf)
      yAway_side := he.trans D.yAway_side
      bottomExtra := none
      bottom_eq := by simp [A]
      lower_clear := fun p hp => Or.inl (hA p hp) }
  exact ⟨D',rfl,rfl⟩

end Poincare4D.H2K
