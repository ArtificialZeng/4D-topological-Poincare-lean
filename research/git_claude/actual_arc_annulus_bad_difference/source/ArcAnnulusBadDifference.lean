import ArcAnnulusBadDifferenceTarget
import Mathlib.LinearAlgebra.Complex.FiniteDimensional


/-!
# CL-ACTUAL-ARC-ANNULUS-BAD-DIFFERENCE: proof

GP-a of Freedman 1982 p.389, the dimension count `1 + 2 < 4` together with its companion `0 + 1 < 2`.

- **Dimension.** The difference map `(s,t) ↦ b t − a s` is `DifferentiableOn` on `I ×ˢ J`, from the two
  `DifferentiableOn` hypotheses alone. The CURRENT arbitrary-set `DifferentiableOn.dimH_image_le` and
  `dimH (I ×ˢ J) ≤ dimH univ = finrank ℝ (ℝ × ℝ²) = 3` give `dimH (badDifference) ≤ 3`. No convexity or
  measurability premise is used; the deprecated convex `ContDiffOn`/`ContDiff` variants are NOT used, and the gate
  checks this.
- **Density.** `dense_compl_of_dimH_lt_finrank`, since `3 < 4 = finrank V`.
- **Exact law.** `v ∈ badDifference ↔ ∃ s ∈ I, t ∈ J, b t = a s + v`. Hence `v ∉ badDifference ↔` the translated
  arc `a + v` misses the annulus, endpoints included.
- **One vector for countable families.** `dimH_iUnion` gives a UNIFORM bound `≤ 3` on the countable union of all
  pair bad sets. Its complement is dense, so `Dense.inter_open_nonempty` with `ball 0 ε` yields one `v`,
  `‖v‖ < ε`, avoiding every pair. No countable intersection of arbitrary dense sets is used.
- **Instances.** `EuclideanSpace ℝ (Fin 4)` (`finrank_euclideanSpace_fin`) and `ℂ × ℂ`
  (`Complex.finrank_real_complex`). The companion: `pointBad p a I = (a − p) '' I` has `dimH ≤ 1 < 2`, for countable
  points and arcs, including `EuclideanSpace ℝ (Fin 2)`.

NOT claimed: the actual arcs or annular shadows, an ambient supported move (GP-b, root's), physical-boundary
preservation, Stage PS, 4.3, K4, DET.
-/
noncomputable section
set_option autoImplicit false
universe u v
namespace Poincare4D.ActualArcAnnulusBadDifferenceProof
open Set Metric
open ActualArcAnnulusBadDifferenceNext

section General
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The difference map is differentiable on the product piece (only `DifferentiableOn` is used). -/
theorem differentiableOn_difference {a : ℝ → V} {I : Set ℝ} {b : ℝ × ℝ → V} {J : Set (ℝ × ℝ)}
    (ha : DifferentiableOn ℝ a I) (hb : DifferentiableOn ℝ b J) :
    DifferentiableOn ℝ (fun p : ℝ × (ℝ × ℝ) => b p.2 - a p.1) (I ×ˢ J) :=
  (hb.comp differentiable_snd.differentiableOn (fun _ hp => hp.2)).sub
    (ha.comp differentiable_fst.differentiableOn (fun _ hp => hp.1))

theorem dimH_univ_three : dimH (univ : Set (ℝ × (ℝ × ℝ))) = 3 := by
  rw [Real.dimH_univ_eq_finrank]
  norm_num [Module.finrank_prod]

theorem dimH_univ_one : dimH (univ : Set ℝ) = 1 := by
  rw [Real.dimH_univ_eq_finrank]
  norm_num

/-- **`dimH ≤ 3`**, through the CURRENT arbitrary-set `DifferentiableOn.dimH_image_le`. -/
theorem dimH_badDifference_le {a : ℝ → V} {I : Set ℝ} {b : ℝ × ℝ → V} {J : Set (ℝ × ℝ)}
    (ha : DifferentiableOn ℝ a I) (hb : DifferentiableOn ℝ b J) : dimH (badDifference a I b J) ≤ 3 :=
  (differentiableOn_difference ha hb).dimH_image_le.trans ((dimH_mono (subset_univ _)).trans dimH_univ_three.le)

theorem mem_badDifference_iff {a : ℝ → V} {I : Set ℝ} {b : ℝ × ℝ → V} {J : Set (ℝ × ℝ)} (v : V) :
    v ∈ badDifference a I b J ↔ ∃ s ∈ I, ∃ t ∈ J, b t = a s + v := by
  constructor
  · rintro ⟨⟨s, t⟩, ⟨hs, ht⟩, h⟩
    change b t - a s = v at h
    refine ⟨s, hs, t, ht, ?_⟩
    rw [← h]
    abel
  · rintro ⟨s, hs, t, ht, h⟩
    refine ⟨(s, t), ⟨hs, ht⟩, ?_⟩
    change b t - a s = v
    rw [h]
    abel

/-- **The exact avoidance law**: `v` is good iff the translated arc misses the annulus (endpoints included). -/
theorem not_mem_badDifference_iff {a : ℝ → V} {I : Set ℝ} {b : ℝ × ℝ → V} {J : Set (ℝ × ℝ)} (v : V) :
    v ∉ badDifference a I b J ↔ Disjoint ((fun s => a s + v) '' I) (b '' J) := by
  rw [mem_badDifference_iff, Set.disjoint_left]
  constructor
  · rintro h _ ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
    exact h ⟨s, hs, t, ht, hst⟩
  · rintro h ⟨s, hs, t, ht, hst⟩
    exact h ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩

theorem dense_compl_of_dimH_le {s : Set V} {d : ℕ} (hs : dimH s ≤ d) (hd : d < Module.finrank ℝ V) :
    Dense sᶜ :=
  dense_compl_of_dimH_lt_finrank (hs.trans_lt (by exact_mod_cast hd))

omit [NormedSpace ℝ V] in
/-- An arbitrarily small vector outside a set with dense complement. -/
theorem exists_small_not_mem {s : Set V} (hs : Dense sᶜ) {ε : ℝ} (hε : 0 < ε) : ∃ v : V, ‖v‖ < ε ∧ v ∉ s := by
  obtain ⟨v, hvb, hv⟩ := hs.inter_open_nonempty (ball 0 ε) isOpen_ball ⟨0, mem_ball_self hε⟩
  exact ⟨v, mem_ball_zero_iff.mp hvb, hv⟩

/-- **(1)** One arc piece and one annulus piece, `finrank V = 4`. -/
theorem single_pair (hV : Module.finrank ℝ V = 4) {a : ℝ → V} {I : Set ℝ} {b : ℝ × ℝ → V} {J : Set (ℝ × ℝ)}
    (ha : DifferentiableOn ℝ a I) (hb : DifferentiableOn ℝ b J) :
    dimH (badDifference a I b J) ≤ 3 ∧ Dense (badDifference a I b J)ᶜ ∧
      (∀ v : V, v ∉ badDifference a I b J ↔ Disjoint ((fun s => a s + v) '' I) (b '' J)) :=
  ⟨dimH_badDifference_le ha hb,
    dense_compl_of_dimH_le (d := 3) (by exact_mod_cast dimH_badDifference_le ha hb) (by omega),
    not_mem_badDifference_iff⟩

/-- **(2)** Countable families: a UNIFORM 3-dimensional bound on the countable union and ONE small vector. -/
theorem family (hV : Module.finrank ℝ V = 4) {ι κ : Type*} [Countable ι] [Countable κ]
    (a : ι → ℝ → V) (I : ι → Set ℝ) (b : κ → ℝ × ℝ → V) (J : κ → Set (ℝ × ℝ))
    (ha : ∀ i, DifferentiableOn ℝ (a i) (I i)) (hb : ∀ j, DifferentiableOn ℝ (b j) (J j)) :
    dimH (⋃ ij : ι × κ, badDifference (a ij.1) (I ij.1) (b ij.2) (J ij.2)) ≤ 3 ∧
      ∀ ε : ℝ, 0 < ε → ∃ v : V, ‖v‖ < ε ∧ ∀ i j, Disjoint ((fun s => a i s + v) '' I i) (b j '' J j) := by
  have hdim : dimH (⋃ ij : ι × κ, badDifference (a ij.1) (I ij.1) (b ij.2) (J ij.2)) ≤ 3 := by
    rw [dimH_iUnion]
    exact iSup_le fun ij => dimH_badDifference_le (ha ij.1) (hb ij.2)
  refine ⟨hdim, fun ε hε => ?_⟩
  obtain ⟨v, hv, hvU⟩ := exists_small_not_mem
    (dense_compl_of_dimH_le (d := 3) (by exact_mod_cast hdim) (by omega)) hε
  refine ⟨v, hv, fun i j => (not_mem_badDifference_iff v).mp fun hm => hvU ?_⟩
  exact mem_iUnion.mpr ⟨(i, j), hm⟩

theorem mem_pointBad_iff (p v : V) (a : ℝ → V) (I : Set ℝ) : p + v ∈ a '' I ↔ v ∈ pointBad p a I := by
  constructor
  · rintro ⟨s, hs, h⟩
    refine ⟨s, hs, ?_⟩
    change a s - p = v
    rw [h]
    abel
  · rintro ⟨s, hs, h⟩
    refine ⟨s, hs, ?_⟩
    change a s - p = v at h
    rw [← h]
    abel

theorem dimH_pointBad_le (p : V) {a : ℝ → V} {I : Set ℝ} (ha : DifferentiableOn ℝ a I) :
    dimH (pointBad p a I) ≤ 1 :=
  (ha.sub_const p).dimH_image_le.trans ((dimH_mono (subset_univ _)).trans dimH_univ_one.le)

/-- **(4)** Companion `0 + 1 < 2`: one small vector moves countably many points off countably many arcs. -/
theorem points_arcs (hV : Module.finrank ℝ V = 2) (P : Set V) (hP : P.Countable) {κ : Type*} [Countable κ]
    (a : κ → ℝ → V) (I : κ → Set ℝ) (ha : ∀ j, DifferentiableOn ℝ (a j) (I j)) :
    (∀ (p v : V) (j : κ), p + v ∈ a j '' I j ↔ v ∈ pointBad p (a j) (I j)) ∧
      dimH (⋃ pj : P × κ, pointBad (pj.1 : V) (a pj.2) (I pj.2)) ≤ 1 ∧
      ∀ ε : ℝ, 0 < ε → ∃ v : V, ‖v‖ < ε ∧ ∀ p ∈ P, ∀ j, p + v ∉ a j '' I j := by
  have : Countable P := hP.to_subtype
  have hdim : dimH (⋃ pj : P × κ, pointBad (pj.1 : V) (a pj.2) (I pj.2)) ≤ 1 := by
    rw [dimH_iUnion]
    exact iSup_le fun pj => dimH_pointBad_le _ (ha pj.2)
  refine ⟨fun p v j => mem_pointBad_iff p v (a j) (I j), hdim, fun ε hε => ?_⟩
  obtain ⟨v, hv, hvU⟩ := exists_small_not_mem
    (dense_compl_of_dimH_le (d := 1) (by exact_mod_cast hdim) (by omega)) hε
  refine ⟨v, hv, fun p hp j hm => hvU ?_⟩
  exact mem_iUnion.mpr ⟨(⟨p, hp⟩, j), (mem_pointBad_iff p v (a j) (I j)).mp hm⟩

end General

theorem finrank_complex_sq : Module.finrank ℝ (ℂ × ℂ) = 4 := by
  rw [Module.finrank_prod, Complex.finrank_real_complex]

/-- **The frozen target.** -/
theorem arcAnnulusBadDifferenceTarget_holds : arcAnnulusBadDifferenceTarget.{u, v} := by
  refine ⟨fun V _ _ _ hV a I b J ha hb => single_pair hV ha hb,
    fun V _ _ _ hV ι κ _ _ a I b J ha hb => family hV a I b J ha hb,
    fun ι κ _ _ a I b J ha hb => (family (finrank_euclideanSpace_fin) a I b J ha hb).2,
    fun ι κ _ _ a I b J ha hb => (family finrank_complex_sq a I b J ha hb).2,
    fun V _ _ _ hV P hP κ _ a I ha => points_arcs hV P hP a I ha,
    fun P hP κ _ a I ha => (points_arcs finrank_euclideanSpace_fin P hP a I ha).2.2⟩

end Poincare4D.ActualArcAnnulusBadDifferenceProof

#print axioms Poincare4D.ActualArcAnnulusBadDifferenceProof.arcAnnulusBadDifferenceTarget_holds
