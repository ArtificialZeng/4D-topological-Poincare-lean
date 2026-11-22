import A3RRawShell

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2F
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open NativeComparisonTransport DifferentialGeometry.Topology

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The same local A1 chart producers, retained before atlas assembly. -/
theorem actual_A1_chart (O : AnchoredOutput seed) {n m : ℕ} (hnm : n < m)
    (x : ↥(O.ends.raw.tail n \ interior (O.ends.raw.tail m))) :
    Nonempty (ShellLocalChart (rawRidge O n m) x) := by
  by_cases hn : x.val ∈ frontier (O.ends.raw.tail n)
  · let N := O.neat n (e1a_lower_frontier_pos O hn)
    apply e1a_active_chart x N (N.frontier_subset hn) (ContinuousLinearEquiv.refl ℝ ℝ)
    · filter_upwards [e1a_shell_lower_germ O hnm hn] with y hy
      exact hy.trans sub_nonneg.symm
    · exact ⟨fun h => h.2,fun h => ⟨Or.inl hn,h⟩⟩
  by_cases hm : x.val ∈ frontier (O.ends.raw.tail m)
  · let N := O.neat m (Nat.zero_lt_of_lt hnm)
    apply e1a_active_chart x N (N.frontier_subset hm) (ContinuousLinearEquiv.neg ℝ)
    · filter_upwards [e1a_shell_upper_germ O hnm hm] with y hy
      simpa only [ContinuousLinearEquiv.neg_apply,neg_nonneg,sub_nonpos] using hy
    · exact ⟨fun h => h.2,fun h => ⟨Or.inr hm,h⟩⟩
  exact e1a_uncut_chart x (e1a_shell_interior_of_off_frontiers O x.property hn hm)
    (fun h => h.1.elim hn hm)

theorem actual_rawRidge_nonempty (O : AnchoredOutput seed) {n m : ℕ} (hnm : n < m) :
    (rawRidge O n m).Nonempty := by
  obtain ⟨x,hf,hb⟩ := positive_frontier_meets_side O .bottom (Nat.zero_lt_of_lt hnm)
  exact ⟨x,Or.inr hf,Or.inl hb⟩

/-- The local chamfer actually removes a corner resident of the anchored
shell. Its native germ is smooth and noncritical on that same chart. -/
theorem chamfer_at_actual_ridge (O : AnchoredOutput seed) {n m : ℕ} (hnm : n < m)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (x : ↥(O.ends.raw.tail n \ interior (O.ends.raw.tail m)))
      (D : ShellLocalChart (rawRidge O n m) x) (g : W U → ℝ),
      x.val ∈ rawRidge O n m ∧
      ContMDiffOn nativeModel 𝓘(ℝ) ∞ g D.domain ∧
      ¬ Morse.IsCriticalPointAt nativeModel g x.val ∧ g x.val < 0 ∧
      ∀ y ∈ D.chart.source, g y.val = chamfer ε ((D.chart y).1.val 0,(D.chart y).2.val 0) := by
  obtain ⟨p,hp⟩ := actual_rawRidge_nonempty O hnm
  let S := O.ends.raw.tail n \ interior (O.ends.raw.tail m)
  let x : S := ⟨p,rawRidge_subset_shell O hnm hp⟩
  let D (y : S) : ShellLocalChart (rawRidge O n m) y :=
    Classical.choice (actual_A1_chart O hnm y)
  obtain ⟨g,hg,hr,heq,_⟩ := chamfer_on_A1_chart D x hε
  refine ⟨x,D x,g,hp,hg,hr,?_,heq⟩
  have hC := (D x).corner.2 (show x.val ∈ rawRidge O n m from hp)
  rw [heq x (D x).center,hC.1,hC.2]
  exact (chamfer_local hε).2.2.1

end Poincare4D.H2F
