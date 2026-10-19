/-
Copyright (c) 2026 DeepSeek Lean proof engineer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ChartHoles

/-!
# DS-024 — the producer of model pre-holes for a prescribed finite set of core points

`DS024.exists_finite_chart_holes_of_model_holes` (in `ChartHoles.lean`) consumes *model
pre-holes*: finitely many model-space centres `y i` and radii `s i` whose doubled balls lie in
`χ.source`, whose `χ`-images avoid the protected set `K`, are pairwise disjoint, and whose
radius-`s i` `χ`-images cover the compact core.  This file supplies the missing **producer** of
those pre-holes from a prescribed finite set `pts : Finset E` of core points, i.e. the honest
finite case of Lashof pp. 305–306: one chart ball per prescribed point.

## Construction

* enumerate `pts` as `y : Fin pts.card → E` using `Finset.equivFin`;
* for each point `y i`, `χ` is continuous at `y i` (`OpenPartialHomeomorph.continuousAt`), the
  set `χ.source` is a neighbourhood of `y i` (the source is open) and `χ ⁻¹' Kᶜ` is a
  neighbourhood of `y i` (`K` is closed and `χ (y i) ∉ K`, via
  `ContinuousAt.preimage_mem_nhds`); hence there is a positive `eps i` with
  `ball (y i) (eps i) ⊆ χ.source ∩ χ ⁻¹' Kᶜ` (`Metric.mem_nhds_iff`);
* the pairwise distances of the finite family of distinct points are positive; `minPairDist y`
  is a positive lower bound, computed as a `Finset.min'` over the pairwise distances (with a
  dummy element `1` inserted so that the defining finset is nonempty also when `m ≤ 1`);
* the radius is `s i = min (eps i / 8) (minPairDist y / 8)`.  Then
  * `0 < s i`,
  * `2 * s i < eps i`, so `closedBall (y i) (2 * s i) ⊆ χ.source` and its `χ`-image avoids `K`,
  * `2 * s i + 2 * s j ≤ minPairDist y / 2 < dist (y i) (y j)` for `i ≠ j`
    (`minPairDist_le`), so the doubled balls are pairwise disjoint
    (`Metric.closedBall_disjoint_closedBall`),
  * `y i ∈ closedBall (y i) (s i)`, so `χ (y i)` lies in the radius-`s i` carrier, which yields
    the covering of the prescribed points.

No hypothesis on `m` is needed: for `pts = ∅` the enumeration is `Fin 0` and all the index-wise
conditions are vacuous while the covering is that of the empty set.  No deduplication is needed
either: a `Finset` has no duplicate elements, so distinct indices are distinct points.

## Main results

* `DS024.exists_model_pre_holes_of_finite` — the producer in the exact requested form; the
  `K`-disjointness is stated against `χ.target ∩ χ '' …` as in the target signature.  Given the
  source containment of the same conjunct, `χ '' closedBall (y i) (2 * s i) ⊆ χ.target`, this is
  equivalent to the transfer lemma's shape `Disjoint (χ '' …) K`.
* `DS024.exists_model_pre_holes_of_finite_carrier` — the same producer with the transfer lemma's
  `K`-disjointness shape, derived from the target-restricted form.
* `DS024.exists_finite_chart_holes_of_finite` — end to end: a prescribed finite set of core
  points whose `χ`-images cover `C \ K` produces the actual finite family of chart balls of the
  corrected DS-024 contract, by composing with
  `DS024.exists_finite_chart_holes_of_model_holes`.

Everything is proved outright: no `sorry`, no extra axioms.
-/

noncomputable section

-- The exact signature of `exists_model_pre_holes_of_finite` is prescribed by the DS-024
-- contract and carries the `[NormedSpace ℝ E]` instance even though the construction only
-- uses the metric structure; silence the corresponding linter.
set_option linter.unusedSectionVars false

open Set Topology Metric
open TopologicalSpace

namespace DS024

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {P : Type*} [TopologicalSpace P]

/-! ### Positive separation of a finite family of distinct points -/

section PairwiseSeparation

variable {α : Type*} [MetricSpace α]

/-- The finite set of pairwise distances of a finite family of points. -/
def pairwiseDist {m : ℕ} (y : Fin m → α) : Finset ℝ :=
  ((Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 ≠ p.2)).image
    (fun p => dist (y p.1) (y p.2))

lemma mem_pairwiseDist {m : ℕ} {y : Fin m → α} {i j : Fin m} (hij : i ≠ j) :
    dist (y i) (y j) ∈ pairwiseDist y := by
  rw [pairwiseDist, Finset.mem_image]
  exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩

/-- A positive lower bound for the pairwise distances of an injective finite family.  The extra
element `1` keeps the defining finset nonempty when `m ≤ 1` (in which case there are no pairs and
the bound is irrelevant). -/
def minPairDist {m : ℕ} (y : Fin m → α) : ℝ :=
  (insert 1 (pairwiseDist y)).min' (Finset.insert_nonempty 1 (pairwiseDist y))

lemma minPairDist_pos {m : ℕ} {y : Fin m → α} (hy : Function.Injective y) :
    0 < minPairDist y := by
  rw [minPairDist]
  rcases Finset.mem_insert.mp
    (Finset.min'_mem (insert 1 (pairwiseDist y)) (Finset.insert_nonempty 1 (pairwiseDist y)))
    with h | h
  · rw [h]; norm_num
  · obtain ⟨p, hp, hpd⟩ := Finset.mem_image.mp h
    rw [← hpd]
    exact dist_pos.mpr fun heq => (Finset.mem_filter.mp hp).2 (hy heq)

lemma minPairDist_le {m : ℕ} {y : Fin m → α} {i j : Fin m} (hij : i ≠ j) :
    minPairDist y ≤ dist (y i) (y j) :=
  Finset.min'_le _ _ (Finset.mem_insert_of_mem (mem_pairwiseDist hij))

end PairwiseSeparation

/-! ### A safe radius around a point of the chart source -/

/-- For a point `x` of the chart source whose image is outside the closed set `K`, there is a
positive radius whose ball is contained in `χ.source` and whose points all map outside `K`. -/
lemma exists_ball_subset_source_inter_compl {E : Type*} [NormedAddCommGroup E]
    {P : Type*} [TopologicalSpace P]
    (χ : OpenPartialHomeomorph E P) (K : Set P) (hK : IsClosed K)
    {x : E} (hx : x ∈ χ.source) (hxK : χ x ∉ K) :
    ∃ ε : ℝ, 0 < ε ∧ ball x ε ⊆ χ.source ∩ χ ⁻¹' Kᶜ := by
  have hcont : ContinuousAt χ x := χ.continuousAt hx
  have h1 : χ.source ∈ 𝓝 x := χ.open_source.mem_nhds hx
  have h2 : χ ⁻¹' Kᶜ ∈ 𝓝 x :=
    hcont.preimage_mem_nhds (hK.isOpen_compl.mem_nhds hxK)
  exact Metric.mem_nhds_iff.1 (Filter.inter_mem h1 h2)

/-! ### The producer of model pre-holes -/

/-- **Model pre-holes from a prescribed finite set of core points.**

For an actual chart `χ`, a closed protected set `K`, and a finite set `pts` of model points each
lying in `χ.source` with `χ`-image outside `K`, there are `m`, centres `y : Fin m → E` and radii
`s : Fin m → ℝ` such that

* every radius is positive,
* every doubled ball lies in the chart source,
* the `χ`-image of every doubled ball (intersected with `χ.target`) avoids `K`,
* the doubled balls are pairwise disjoint,
* the `χ`-images of the prescribed points are covered by the radius-`s i` carriers.

This is the finite case of the pp. 305–306 construction: one chart ball per prescribed core
point. -/
theorem exists_model_pre_holes_of_finite
    (χ : OpenPartialHomeomorph E P) (K : Set P) (hK : IsClosed K)
    (pts : Finset E) (hsrc : ∀ x ∈ pts, x ∈ χ.source)
    (hKdisj : ∀ x ∈ pts, χ x ∉ K) :
    ∃ (m : ℕ) (y : Fin m → E) (s : Fin m → ℝ),
      (∀ i, 0 < s i) ∧
      (∀ i, closedBall (y i) (2 * s i) ⊆ χ.source) ∧
      (∀ i, Disjoint (χ.target ∩ χ '' closedBall (y i) (2 * s i)) K) ∧
      (Pairwise fun i j => Disjoint (closedBall (y i) (2 * s i))
        (closedBall (y j) (2 * s j))) ∧
      ((fun x => χ x) '' (pts : Set E) ⊆ ⋃ i, χ '' closedBall (y i) (s i)) := by
  classical
  -- enumerate the prescribed points
  let m := pts.card
  let e : ↥pts ≃ Fin m := pts.equivFin
  let y : Fin m → E := fun i => (e.symm i).val
  have hy_mem : ∀ i, y i ∈ pts := fun i => (e.symm i).2
  have hy_inj : Function.Injective y := by
    intro i j hij
    exact e.symm.injective (Subtype.ext hij)
  -- a safe radius at each prescribed point
  choose eps heps_pos heps_sub using fun i =>
    exists_ball_subset_source_inter_compl χ K hK (hsrc (y i) (hy_mem i))
      (hKdisj (y i) (hy_mem i))
  -- the uniform radius
  let s : Fin m → ℝ := fun i => min (eps i / 8) (minPairDist y / 8)
  have hDpos : 0 < minPairDist y := minPairDist_pos hy_inj
  have hs : ∀ i, 0 < s i := by
    intro i
    dsimp only [s]
    exact lt_min (by linarith [heps_pos i]) (by linarith)
  -- each doubled ball sits in the per-point safe region
  have hball : ∀ i, closedBall (y i) (2 * s i) ⊆ ball (y i) (eps i) := by
    intro i
    apply Metric.closedBall_subset_ball
    have hle : s i ≤ eps i / 8 := by
      dsimp only [s]
      exact min_le_left _ _
    linarith [heps_pos i]
  have hsafe : ∀ i, closedBall (y i) (2 * s i) ⊆ χ.source ∩ χ ⁻¹' Kᶜ :=
    fun i => (hball i).trans (heps_sub i)
  have hsrc' : ∀ i, closedBall (y i) (2 * s i) ⊆ χ.source :=
    fun i => (hsafe i).trans Set.inter_subset_left
  -- the doubled balls avoid the protected set
  have hKd : ∀ i, Disjoint (χ.target ∩ χ '' closedBall (y i) (2 * s i)) K := by
    intro i
    have himg : χ '' closedBall (y i) (2 * s i) ⊆ Kᶜ :=
      image_subset_iff.mpr ((hsafe i).trans Set.inter_subset_right)
    exact Disjoint.mono_left Set.inter_subset_right
      (Set.disjoint_left.mpr fun z hz hzK => himg hz hzK)
  -- the doubled balls are pairwise disjoint
  have hdisj : Pairwise fun i j => Disjoint (closedBall (y i) (2 * s i))
      (closedBall (y j) (2 * s j)) := by
    intro i j hij
    apply Metric.closedBall_disjoint_closedBall
    have h1 : s i ≤ minPairDist y / 8 := by
      dsimp only [s]
      exact min_le_right _ _
    have h2 : s j ≤ minPairDist y / 8 := by
      dsimp only [s]
      exact min_le_right _ _
    have h3 : minPairDist y ≤ dist (y i) (y j) := minPairDist_le hij
    linarith
  -- the prescribed points are covered by the radius-`s i` carriers
  have hcov : (fun x => χ x) '' (pts : Set E) ⊆ ⋃ i, χ '' closedBall (y i) (s i) := by
    rintro z ⟨x, hx, rfl⟩
    have hx' : x ∈ pts := hx
    refine Set.mem_iUnion.mpr ⟨e ⟨x, hx'⟩, ?_⟩
    have hy : y (e ⟨x, hx'⟩) = x := by
      show ((e.symm (e ⟨x, hx'⟩)).val : E) = x
      rw [Equiv.symm_apply_apply]
    rw [hy]
    exact Set.mem_image_of_mem χ (Metric.mem_closedBall_self (le_of_lt (hs _)))
  exact ⟨m, y, s, hs, hsrc', hKd, hdisj, hcov⟩

/-- The producer with the `K`-disjointness shape consumed by
`exists_finite_chart_holes_of_model_holes` (`χ '' …` instead of `χ.target ∩ χ '' …`).  The two
forms are equivalent here because the doubled balls lie in `χ.source`, so their `χ`-images lie in
`χ.target`. -/
theorem exists_model_pre_holes_of_finite_carrier
    (χ : OpenPartialHomeomorph E P) (K : Set P) (hK : IsClosed K)
    (pts : Finset E) (hsrc : ∀ x ∈ pts, x ∈ χ.source)
    (hKdisj : ∀ x ∈ pts, χ x ∉ K) :
    ∃ (m : ℕ) (y : Fin m → E) (s : Fin m → ℝ),
      (∀ i, 0 < s i) ∧
      (∀ i, closedBall (y i) (2 * s i) ⊆ χ.source) ∧
      (∀ i, Disjoint (χ '' closedBall (y i) (2 * s i)) K) ∧
      (Pairwise fun i j => Disjoint (closedBall (y i) (2 * s i))
        (closedBall (y j) (2 * s j))) ∧
      ((fun x => χ x) '' (pts : Set E) ⊆ ⋃ i, χ '' closedBall (y i) (s i)) := by
  obtain ⟨m, y, s, hs, hsrc', hKd, hdisj, hcov⟩ :=
    exists_model_pre_holes_of_finite χ K hK pts hsrc hKdisj
  refine ⟨m, y, s, hs, hsrc', fun i => ?_, hdisj, hcov⟩
  exact (hKd i).mono_left
    (Set.subset_inter (image_subset_target χ (hsrc' i)) (subset_rfl))

/-- **End to end: chart holes from a prescribed finite set of core points.**

If the prescribed finite set `pts` of model points covers the compact core `C \ K` through `χ`,
then the corrected DS-024 finite geometry holds: finitely many actual charts `c i` with the
doubled unit ball in their source, pairwise disjoint doubled carriers inside `χ.target \ K`, and
the radius-`1` carriers covering `C \ K`. -/
theorem exists_finite_chart_holes_of_finite
    (χ : OpenPartialHomeomorph E P) (C K : Set P) (hK : IsClosed K)
    (pts : Finset E) (hsrc : ∀ x ∈ pts, x ∈ χ.source)
    (hKdisj : ∀ x ∈ pts, χ x ∉ K)
    (hcov : C \ K ⊆ (fun x => χ x) '' (pts : Set E)) :
    ∃ (m : ℕ) (c : Fin m → OpenPartialHomeomorph E P),
      (∀ i, closedBall (0 : E) 2 ⊆ (c i).source) ∧
      Pairwise (fun i j => Disjoint (c i '' closedBall (0 : E) 2)
        (c j '' closedBall (0 : E) 2)) ∧
      (∀ i, c i '' closedBall (0 : E) 2 ⊆ χ.target \ K) ∧
      (C \ K ⊆ ⋃ i, c i '' closedBall (0 : E) 1) := by
  obtain ⟨m, y, s, hs, hsrc', hKd, hdisj, hpts⟩ :=
    exists_model_pre_holes_of_finite_carrier χ K hK pts hsrc hKdisj
  have hcov' : C \ K ⊆ ⋃ i, χ '' closedBall (y i) (s i) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := hcov hz
    exact hpts ⟨x, hx, rfl⟩
  exact ⟨m, exists_finite_chart_holes_of_model_holes χ C K m y s hs hsrc' hKd hdisj hcov'⟩

/-! ### Non-vacuity calibration -/

/-- All hypotheses of `exists_finite_chart_holes_of_finite` are simultaneously satisfiable: the
identity chart on `ℝ`, the protected set `K = ∅`, the core `C = {0}` and the single prescribed
point `0`.  The resulting family of chart balls is nonempty and covers `{0}`. -/
theorem calibration_finite_chart_holes :
    ∃ (m : ℕ) (c : Fin m → OpenPartialHomeomorph ℝ ℝ),
      0 < m ∧
      (∀ i, closedBall (0 : ℝ) 2 ⊆ (c i).source) ∧
      (∀ i, c i '' closedBall (0 : ℝ) 2 ⊆ (OpenPartialHomeomorph.refl ℝ).target \ ∅) ∧
      ({0} ⊆ ⋃ i, c i '' closedBall (0 : ℝ) 1) := by
  obtain ⟨m, c, hsrc, _hpair, hKt, hcov⟩ :=
    exists_finite_chart_holes_of_finite (P := ℝ) (OpenPartialHomeomorph.refl ℝ) {0} ∅
      isClosed_empty {0} (by intro x _; simp) (by intro x _; simp)
      (by
        intro z hz
        exact ⟨z, by simpa using hz.1, rfl⟩)
  have hcov' : ({0} : Set ℝ) ⊆ ⋃ i, c i '' closedBall (0 : ℝ) 1 := by
    simpa using hcov
  have h0 : (0 : ℝ) ∈ ⋃ i, c i '' closedBall (0 : ℝ) 1 := hcov' (by simp)
  obtain ⟨i, _⟩ := Set.mem_iUnion.mp h0
  exact ⟨m, c, i.pos, hsrc, hKt, hcov'⟩

end DS024
