/-
DS-002-PROPER-RAY-GEOMETRY
Chart-local polygonal avoidance with fixed endpoints.

This is the first consumed geometric step of the Freedman/Lashof proper-ray
construction on the original topological 4-manifold: inside a chart codomain
that is an open convex set (e.g. a ball in the original chart), join two
prescribed points while avoiding a finite forbidden set and staying in the
chart.  The proof is a localization of Mathlib's countable-complement
path-connectedness construction, with the extra constraint that the two
straight segments stay in the convex open set.
-/
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finrank

open Set
open scoped Convex

namespace Freedman4D

section TopologicalVectorSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul ℝ E]

/-- **Chart-local polygonal avoidance, fixed endpoints.**

Let `U` be open and convex in a real topological vector space of dimension
`> 1` (a chart ball in dimension four), let `F` be a finite forbidden set, and
let `a b ∈ U` avoid `F`.  Then `a` and `b` are joined by a path that stays in
`U` and avoids `F` everywhere.  The path is the two-segment polygonal path
through an explicitly chosen intermediate point `z`; both segments lie in `U`
by convexity and miss `F` by the choice of `z`. -/
theorem exists_joinedIn_convex_compl_finset
    (h : 1 < Module.rank ℝ E) {U : Set E} (hUopen : IsOpen U)
    (hUconv : Convex ℝ U) (F : Finset E) {a b : E} (ha : a ∈ U) (hb : b ∈ U)
    (haF : a ∉ (F : Set E)) (hbF : b ∉ (F : Set E)) :
    JoinedIn (U ∩ (F : Set E)ᶜ) a b := by
  have hnt : Nontrivial E := (rank_pos_iff_nontrivial (R := ℝ)).1 (zero_lt_one.trans h)
  by_cases hab : a = b
  · subst b
    exact JoinedIn.refl ⟨ha, haF⟩
  let c : E := (2 : ℝ)⁻¹ • (a + b)
  let x : E := (2 : ℝ)⁻¹ • (b - a)
  have Ia : c - x = a := by
    simp only [c, x]
    module
  have Ib : c + x = b := by
    simp only [c, x]
    module
  have hx0 : x ≠ 0 := by
    simpa [x] using sub_ne_zero.2 (Ne.symm hab)
  obtain ⟨y, hy⟩ : ∃ y, LinearIndependent ℝ ![x, y] :=
    exists_linearIndependent_pair_of_one_lt_rank h hx0
  have hFc : (F : Set E).Countable := F.finite_toSet.countable
  -- Bad parameters for the segment from `c + x = b`.
  have hA : Set.Countable {t : ℝ |
      (segment ℝ (c + x) (c + t • y) ∩ (F : Set E)).Nonempty} := by
    apply countable_ofPred_nonempty_of_disjoint _ (fun t => inter_subset_right) hFc
    intro t t' htt'
    apply disjoint_iff_inter_eq_empty.2
    have N : ({c + x} : Set E) ∩ (F : Set E) = ∅ := by
      simpa only [singleton_inter_eq_empty, Ib] using hbF
    rw [inter_assoc, inter_comm (F : Set E), inter_assoc, inter_self, ← inter_assoc,
      ← subset_empty_iff, ← N]
    apply inter_subset_inter_left
    apply Eq.subset
    exact segment_inter_eq_endpoint_of_linearIndependent_of_ne hy htt'.symm c
  -- Bad parameters for the segment from `c - x = a`.
  have hB : Set.Countable {t : ℝ |
      (segment ℝ (c - x) (c + t • y) ∩ (F : Set E)).Nonempty} := by
    apply countable_ofPred_nonempty_of_disjoint _ (fun t => inter_subset_right) hFc
    intro t t' htt'
    apply disjoint_iff_inter_eq_empty.2
    have N : ({c - x} : Set E) ∩ (F : Set E) = ∅ := by
      simpa only [singleton_inter_eq_empty, Ia] using haF
    rw [inter_assoc, inter_comm (F : Set E), inter_assoc, inter_self, ← inter_assoc,
      ← subset_empty_iff, ← N]
    apply inter_subset_inter_left
    rw [sub_eq_add_neg _ x]
    apply Eq.subset
    apply segment_inter_eq_endpoint_of_linearIndependent_of_ne _ htt'.symm
    convert hy.units_smul ![-1, 1]
    simp [← List.ofFn_inj]
  -- The midpoint of the two endpoints lies in the convex set.
  have hc : c ∈ U := by
    have hstar := hUconv ha hb (a := (2 : ℝ)⁻¹) (b := (2 : ℝ)⁻¹)
      (by norm_num) (by norm_num) (by norm_num)
    simpa [c, smul_add] using hstar
  -- For small `t`, the intermediate point `c + t • y` still lies in `U`.
  have hcont : Continuous (fun t : ℝ => c + t • y) := by fun_prop
  have hpre : (fun t : ℝ => c + t • y) ⁻¹' U ∈ nhds (0 : ℝ) := by
    have hc0 : (fun t : ℝ => c + t • y) 0 ∈ U := by simpa using hc
    exact hcont.continuousAt.preimage_mem_nhds (hUopen.mem_nhds hc0)
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hpre
  -- Choose `t` avoiding the countable bad set and staying in `(-ε, ε)`.
  obtain ⟨t, htbad, htIoo⟩ :=
    (hA.union hB).dense_compl ℝ |>.exists_mem_open (U := Set.Ioo (-ε) ε) isOpen_Ioo
      ⟨0, by simp [hε]⟩
  have hzU : c + t • y ∈ U := by
    apply hεU
    rw [Metric.mem_ball]
    simpa [Real.dist_eq] using (abs_lt.2 ⟨htIoo.1, htIoo.2⟩)
  have htA : segment ℝ (c + x) (c + t • y) ∩ (F : Set E) = ∅ := by
    have hh := htbad
    simp only [mem_compl_iff, mem_union, mem_setOf_eq, not_or,
      not_nonempty_iff_eq_empty] at hh
    exact hh.1
  have htB : segment ℝ (c - x) (c + t • y) ∩ (F : Set E) = ∅ := by
    have hh := htbad
    simp only [mem_compl_iff, mem_union, mem_setOf_eq, not_or,
      not_nonempty_iff_eq_empty] at hh
    exact hh.2
  -- The two straight segments avoid `F`.
  have hsegA : segment ℝ a (c + t • y) ⊆ (F : Set E)ᶜ := by
    rw [subset_compl_iff_disjoint_right, disjoint_iff_inter_eq_empty]
    rw [← Ia]
    exact htB
  have hsegB : segment ℝ b (c + t • y) ⊆ (F : Set E)ᶜ := by
    rw [subset_compl_iff_disjoint_right, disjoint_iff_inter_eq_empty]
    rw [← Ib]
    exact htA
  -- Both segments also stay in `U` by convexity.
  have JA : JoinedIn (U ∩ (F : Set E)ᶜ) a (c + t • y) := by
    apply JoinedIn.of_segment_subset
    intro p hp
    exact ⟨hUconv.segment_subset ha hzU hp, hsegA hp⟩
  have JB : JoinedIn (U ∩ (F : Set E)ᶜ) b (c + t • y) := by
    apply JoinedIn.of_segment_subset
    intro p hp
    exact ⟨hUconv.segment_subset hb hzU hp, hsegB hp⟩
  exact JA.trans JB.symm

/-- Unbundled form of chart-local polygonal avoidance. -/
theorem exists_path_mem_convex_avoiding_finset
    (h : 1 < Module.rank ℝ E) {U : Set E} (hUopen : IsOpen U)
    (hUconv : Convex ℝ U) (F : Finset E) {a b : E} (ha : a ∈ U) (hb : b ∈ U)
    (haF : a ∉ (F : Set E)) (hbF : b ∉ (F : Set E)) :
    ∃ γ : Path a b, (∀ t, γ t ∈ U) ∧ (∀ t, γ t ∉ (F : Set E)) := by
  obtain ⟨γ, hγ⟩ :=
    exists_joinedIn_convex_compl_finset h hUopen hUconv F ha hb haF hbF
  exact ⟨γ, fun t => (hγ t).1, fun t => (hγ t).2⟩

end TopologicalVectorSpace

/-- **Four-dimensional chart-ball avoidance.**

The concrete chart-local producer in `E4 = EuclideanSpace ℝ (Fin 4)`: two
points of an open ball can be joined by a path inside the ball avoiding a
prescribed finite set.  This is the form consumed after applying an inverse
original chart of the topological 4-manifold. -/
theorem exists_path_mem_ball_avoiding_finset
    (c : EuclideanSpace ℝ (Fin 4)) {ρ : ℝ} (hρ : 0 < ρ)
    (F : Finset (EuclideanSpace ℝ (Fin 4)))
    {a b : EuclideanSpace ℝ (Fin 4)}
    (ha : a ∈ Metric.ball c ρ) (hb : b ∈ Metric.ball c ρ)
    (haF : a ∉ (F : Set (EuclideanSpace ℝ (Fin 4))))
    (hbF : b ∉ (F : Set (EuclideanSpace ℝ (Fin 4)))) :
    ∃ γ : Path a b, (∀ t, γ t ∈ Metric.ball c ρ) ∧
      (∀ t, γ t ∉ (F : Set (EuclideanSpace ℝ (Fin 4)))) := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    apply Module.one_lt_rank_of_one_lt_finrank
    rw [finrank_euclideanSpace_fin]
    norm_num
  exact exists_path_mem_convex_avoiding_finset hrank Metric.isOpen_ball
    (convex_ball c ρ) F ha hb haF hbF

end Freedman4D
