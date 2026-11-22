import E1AShell
import E1AActiveChart

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2F
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The exact original compact closed shell for any two ordered raw cuts.
At a positive active cut the physical-side regularity comes from H1. -/
theorem e1a_shell (O : AnchoredOutput seed) {n m : ℕ} (hnm : n < m) :
    Nonempty (UnroundedShell (O.ends.raw.tail n \ interior (O.ends.raw.tail m))
      ((frontier (O.ends.raw.tail n) ∪ frontier (O.ends.raw.tail m)) ∩ cylinderBoundary U)) := by
  classical
  let T := O.ends.raw.tail
  let S := T n \ interior (T m)
  let C := (frontier (T n) ∪ frontier (T m)) ∩ cylinderBoundary U
  have chart (x : S) : Nonempty (ShellLocalChart C x) := by
    by_cases hn : x.val ∈ frontier (T n)
    · let N := O.neat n (e1a_lower_frontier_pos O hn)
      have hx := N.frontier_subset hn
      apply e1a_active_chart x N hx (ContinuousLinearEquiv.refl ℝ ℝ)
      · filter_upwards [e1a_shell_lower_germ O hnm hn] with y hy
        exact hy.trans sub_nonneg.symm
      · exact ⟨fun h => h.2,fun h => ⟨Or.inl hn,h⟩⟩
    by_cases hm : x.val ∈ frontier (T m)
    · let N := O.neat m (Nat.zero_lt_of_lt hnm)
      have hx := N.frontier_subset hm
      apply e1a_active_chart x N hx (ContinuousLinearEquiv.neg ℝ)
      · filter_upwards [e1a_shell_upper_germ O hnm hm] with y hy
        simpa only [ContinuousLinearEquiv.neg_apply,neg_nonneg,sub_nonpos] using hy
      · exact ⟨fun h => h.2,fun h => ⟨Or.inr hm,h⟩⟩
    exact e1a_uncut_chart x (e1a_shell_interior_of_off_frontiers O x.property hn hm)
      (fun h => h.1.elim hn hm)
  let D : ∀ x : S, ShellLocalChart C x := fun x => Classical.choice (chart x)
  exact ⟨unroundedShellOfCharts D (tail_shell_compact O n m) (e1a_shell_nonempty O hnm)⟩

theorem e1a_a1_of_selection {O : AnchoredOutput seed} {w : Windows O}
    (h : E1SelectionR2 w) : A1Target w := by
  intro i
  have hc := h.1.2.2.1 i
  exact ⟨e1a_shell O hc.1,e1a_shell O hc.2.1,e1a_shell O (hc.1.trans hc.2.1)⟩

/-- Frozen A1 on the same windows as the audited selection. -/
theorem e1a_a1 (O : AnchoredOutput seed) : A1Target (e1aWindows O) :=
  e1a_a1_of_selection (e1a_selection_holds O)

end Poincare4D.H2F
