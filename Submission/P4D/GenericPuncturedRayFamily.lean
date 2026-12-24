/-
Copyright (c) 2026 DeepSeek Lean proof engineer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.PureEndCorridor
import Submission.P4D.DS003CorridorsReview
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-!
# Genuine arbitrary-index punctured chart family in `E⁴`

This file produces, for an **arbitrary** index type `ι`, actual regular-ray charts
`R : ι → RegularRayChart P 3` whose centers are the prescribed original points
`q : ι → P`, whose whole chart ranges stay inside the threefold radial ball, whose
whole ranges are pairwise disjoint, and whose ranges form a locally finite family;
the same literal `AnchoredFlatChartFamily P 3 ι` is then constructed with `p = q`.

The two intrinsic hypotheses on the original configuration are exactly:

* every positive radius has only finitely many prescribed points of norm at least it
  (the puncture-convergence hypothesis; it is *not* countability of `ι`), and
* distinct prescribed points are not positive multiples of one another.

No arithmetic or recursion on the index is used.  The argument is the elementary
fixed-point argument: for `x ≠ 0` any meeting stem forces `‖q i‖ ≥ ‖x‖ / 4`, so the
given finite-superlevel hypothesis supplies a finite candidate set.  Individual
stems are closed in `P` (not in `E⁴`, where the deleted zero is the only missing
endpoint) and are separated pointwise by the second hypothesis.  Accepted
`DS003CorridorsReview` then thickens the stems to disjoint locally finite open
corridors with closure control, and accepted `PureEndCorridor` produces one actual
regular-ray chart inside each corridor.

## Attribution

The Nat-indexed stem/corridor/chart derivation is due to Codex in
`research/git_codex/punctured_radial_stem_family/sources/PuncturedRadialStemFamily.lean`
(SHA-256 `a605f5481cc6024dc13fc21e2b622de42c08b02a8c7e275eb6af1ce2bd36fac9`,
author commit `89cc0a37998e96aceb0e9308c29edaf160a1a5b7`) and
`research/git_codex/punctured_regular_ray_family/sources/PuncturedRegularRayFamily.lean`
(SHA-256 `07a9a5615417514a06a2efa9942348cb05764bf5944224106fd99905b5d33b7f`,
author commit `2cd172367e393581bce5b6269c93685315153815`).  Those are proof-reading
references only: this module imports neither pending Nat-family module, generalizes
the index to `ι : Type*`, and every proof below is recompiled in this fresh namespace.
-/
noncomputable section
set_option autoImplicit false
namespace GenericPuncturedRayFamily

open Set Topology
open LashofTubeAssembly
open LashofTubeAssembly.AnchoredFlatChartFamily

variable {ι : Type*}

/-- The ambient Euclidean four-space. -/
abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The punctured origin. -/
abbrev P := ({0}ᶜ : Set E4)

/-- The closed radial stem from the original center `q` out to twice its radius,
with the deleted zero as the only possible missing endpoint. -/
def stem (q : P) : Set P :=
  {x | ∃ t : ℝ, 0 < t ∧ t ≤ 2 ∧ (x : E4) = t • (q : E4)}

/-- Every original center belongs to its actual nonempty stem. -/
theorem center_mem_stem (q : P) : q ∈ stem q :=
  ⟨1, by norm_num, by norm_num, by simp⟩

/-- The stem is closed in the punctured space: its only closure point in the ambient
space would be the deleted zero. -/
theorem isClosed_stem (q : P) : IsClosed (stem q) := by
  let f : ℝ → E4 := fun t => t • (q : E4)
  have hf : Continuous f := continuous_id.smul continuous_const
  have he : stem q = Subtype.val ⁻¹' (f '' Icc (0 : ℝ) 2) := by
    ext x
    constructor
    · rintro ⟨t, ht, ht2, hx⟩
      exact ⟨t, ⟨ht.le, ht2⟩, hx.symm⟩
    · rintro ⟨t, ht, hx⟩
      have htne : t ≠ 0 := by
        intro hz
        apply x.property
        rw [← hx, hz]
        simp [f]
      exact ⟨t, lt_of_le_of_ne ht.1 (Ne.symm htne), ht.2, hx.symm⟩
  rw [he]
  exact (isCompact_Icc.image hf).isClosed.preimage continuous_subtype_val

/-- Distinct original directions have disjoint stems. -/
theorem disjoint_stems (q r : P)
    (hsep : ∀ a : ℝ, 0 < a → (q : E4) ≠ a • (r : E4)) :
    Disjoint (stem q) (stem r) := by
  rw [Set.disjoint_left]
  rintro x ⟨t, ht, ht2, hx⟩ ⟨u, hu, hu2, hy⟩
  apply hsep (t⁻¹ * u) (mul_pos (inv_pos.mpr ht) hu)
  have he := congrArg (fun z : E4 => t⁻¹ • z) (hx.symm.trans hy)
  simpa [smul_smul, ne_of_gt ht] using he

/-- For an arbitrary index type, the only possible accumulation of the shrinking stems
is the deleted zero.  The given finite-superlevel hypothesis is used once, at
`ε = ‖x‖ / 4`, with no countability or enumeration of `ι`. -/
theorem locallyFinite_stems (q : ι → P)
    (hfinite : ∀ ε : ℝ, 0 < ε → {i : ι | ε ≤ ‖(q i : E4)‖}.Finite) :
    LocallyFinite (fun i => stem (q i)) := by
  intro x
  have hx : 0 < ‖(x : E4)‖ := norm_pos_iff.mpr x.property
  let U : Set P := {y | ‖(x : E4)‖ / 2 < ‖(y : E4)‖}
  have hU : IsOpen U :=
    isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val)
  refine ⟨U, hU.mem_nhds (by change ‖(x : E4)‖ / 2 < ‖(x : E4)‖; linarith),
    (hfinite (‖(x : E4)‖ / 4) (by positivity)).subset ?_⟩
  rintro i ⟨y, ⟨t, ht, ht2, hy⟩, hyU⟩
  change ‖(x : E4)‖ / 4 ≤ ‖(q i : E4)‖
  have hynorm : ‖(y : E4)‖ ≤ 2 * ‖(q i : E4)‖ := by
    rw [hy, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    exact mul_le_mul_of_nonneg_right ht2 (norm_nonneg _)
  change ‖(x : E4)‖ / 2 < ‖(y : E4)‖ at hyU
  linarith

/-- Actual controlled corridors from only the original radial points and their
puncture-convergence/separation conditions.  No stem closedness, local finiteness,
or desired-corridor certificate is supplied as an input. -/
theorem exists_controlled_corridors (q : ι → P)
    (hfinite : ∀ ε : ℝ, 0 < ε → {i : ι | ε ≤ ‖(q i : E4)‖}.Finite)
    (hsep : ∀ i j : ι, i ≠ j → ∀ a : ℝ, 0 < a →
      (q i : E4) ≠ a • (q j : E4)) :
    ∃ O : ι → Set P,
      (∀ i, IsOpen (O i)) ∧ (∀ i, stem (q i) ⊆ O i) ∧
      (∀ i, closure (O i) ⊆ {x : P | ‖(x : E4)‖ < 3 * ‖(q i : E4)‖}) ∧
      (∀ i j, i ≠ j → Disjoint (closure (O i)) (closure (O j))) ∧
      LocallyFinite O := by
  apply DisjointCorridors.exists_locallyFinite_disjoint_open_thickenings
    (fun i => stem (q i)) (fun i => {x : P | ‖(x : E4)‖ < 3 * ‖(q i : E4)‖})
    (fun i => isClosed_stem (q i)) (locallyFinite_stems q hfinite)
    (fun i j hij => disjoint_stems (q i) (q j) (hsep i j hij))
    (fun i => isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const)
  intro i x hx
  obtain ⟨t, ht, ht2, hxt⟩ := hx
  change ‖(x : E4)‖ < 3 * ‖(q i : E4)‖
  rw [hxt, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  have hq : 0 < ‖(q i : E4)‖ := norm_pos_iff.mpr (q i).property
  nlinarith

/-- **Generic regular-ray chart family.**  For an arbitrary index type, produce actual
charts with the prescribed centers, whole-range radial control, pairwise disjoint whole
ranges and local finiteness. -/
theorem exists_regular_ray_family (q : ι → P)
    (hfinite : ∀ ε : ℝ, 0 < ε → {i : ι | ε ≤ ‖(q i : E4)‖}.Finite)
    (hsep : ∀ i j : ι, i ≠ j → ∀ a : ℝ, 0 < a →
      (q i : E4) ≠ a • (q j : E4)) :
    ∃ R : ι → RegularRayChart P 3,
      (∀ i, (R i).center = q i) ∧
      (∀ i, range (R i).F ⊆ {x : P | ‖(x : E4)‖ < 3 * ‖(q i : E4)‖}) ∧
      (∀ i j, i ≠ j → Disjoint (range (R i).F) (range (R j).F)) ∧
      LocallyFinite (fun i => range (R i).F) := by
  obtain ⟨O, hO, hS, hbound, hdisj, hLF⟩ :=
    exists_controlled_corridors q hfinite hsep
  have hcharts (i : ι) : ∃ r : RegularRayChart P 3,
      r.center = q i ∧ range r.F ⊆ O i :=
    PureEndCorridor.exists_regular_in_radial_corridor (q i) (O i) (hO i)
      (by simpa [stem, PureEndCorridor.radialStem] using hS i)
  choose R hcenter hrange using hcharts
  refine ⟨R, hcenter, ?_, ?_, ?_⟩
  · intro i x hx
    exact hbound i (subset_closure (hrange i hx))
  · intro i j hij
    exact (hdisj i j hij).mono
      (fun _ hx => subset_closure (hrange i hx))
      (fun _ hx => subset_closure (hrange j hx))
  · exact hLF.subset hrange

private theorem chartHomeomorph_of_eq_center (r : RegularRayChart P 3) (x : P)
    (hx : x = r.center) (hxU : x ∈ r.chartDomain) :
    r.chartHomeomorph ⟨x, hxU⟩ = (1, 0) := by
  subst hx
  simpa using r.chartHomeomorph_center

/-- **Generic anchored family.**  The same literal `AnchoredFlatChartFamily P 3 ι` is
populated from the produced charts; its center field is the original `q`, and the same
radial bound, whole-domain disjointness and local finiteness hold for `A.U`. -/
theorem exists_anchored_family (q : ι → P)
    (hfinite : ∀ ε : ℝ, 0 < ε → {i : ι | ε ≤ ‖(q i : E4)‖}.Finite)
    (hsep : ∀ i j : ι, i ≠ j → ∀ a : ℝ, 0 < a →
      (q i : E4) ≠ a • (q j : E4)) :
    ∃ A : LashofTubeAssembly.AnchoredFlatChartFamily P 3 ι,
      (∀ i, A.p i = q i) ∧
      (∀ i, A.U i ⊆ {x : P | ‖(x : E4)‖ < 3 * ‖(q i : E4)‖}) ∧
      (∀ i j, i ≠ j → Disjoint (A.U i) (A.U j)) ∧ LocallyFinite A.U := by
  obtain ⟨R, hc, hb, hd, hl⟩ := exists_regular_ray_family q hfinite hsep
  let A : LashofTubeAssembly.AnchoredFlatChartFamily P 3 ι :=
    { U := fun i => range (R i).F
      hUopen := fun i => (R i).chartDomain_open
      φ := fun i => (R i).chartHomeomorph
      T := fun i => (R i).tube
      hTU := fun i => (R i).tube_subset_chartDomain
      hTclosed := fun i => (R i).tube_closed
      hT := by
        rintro i ⟨x, hx⟩
        obtain ⟨y, rfl⟩ := hx
        have h := (R i).chartHomeomorph_apply y.1
          ((R i).tube_subset_chartDomain ⟨y, rfl⟩)
        show ((R i).chartHomeomorph
          ⟨(R i).F y.1, (R i).tube_subset_chartDomain ⟨y, rfl⟩⟩ :
            ℝ × EuclideanSpace ℝ (Fin 3)) ∈ HalfSpace 3
        rw [h]
        exact y.2
      hcov := by
        rintro i ⟨x, hx⟩ hy
        obtain ⟨z, rfl⟩ := hx
        have hz : z ∈ HalfSpace 3 := by
          have h := (R i).chartHomeomorph_apply z ⟨z, rfl⟩
          rw [← h]
          exact hy
        exact ⟨⟨z, hz⟩, rfl⟩
      hdisj := fun i j hij => (hd i j hij).mono
        (R i).tube_subset_chartDomain (R j).tube_subset_chartDomain
      hUlf := hl
      p := q
      hpU := fun i => by
        rw [← hc i]
        exact (R i).center_mem_chartDomain
      hcenter := fun i =>
        chartHomeomorph_of_eq_center (R i) (q i) (hc i).symm _ }
  exact ⟨A, fun i => rfl, hb, hd, hl⟩

/-- Countable/`ℕ` specialization needed by the original consumer: it is the generic
producer instantiated at `ι = ℕ`, with no extra hypothesis. -/
theorem exists_anchored_family_nat (q : ℕ → P)
    (hfinite : ∀ ε : ℝ, 0 < ε → {n : ℕ | ε ≤ ‖(q n : E4)‖}.Finite)
    (hsep : ∀ i j : ℕ, i ≠ j → ∀ a : ℝ, 0 < a →
      (q i : E4) ≠ a • (q j : E4)) :
    ∃ A : LashofTubeAssembly.AnchoredFlatChartFamily P 3 ℕ,
      (∀ n, A.p n = q n) ∧
      (∀ n, A.U n ⊆ {x : P | ‖(x : E4)‖ < 3 * ‖(q n : E4)‖}) ∧
      (∀ i j, i ≠ j → Disjoint (A.U i) (A.U j)) ∧ LocallyFinite A.U :=
  exists_anchored_family q hfinite hsep

/-! ## Nonvacuity: the empty-index boundary and an actual two-chart family -/

/-- The empty index type is a genuine boundary case of the generic producer. -/
theorem empty_index_nonvacuous :
    ∃ R : Empty → RegularRayChart P 3,
      (∀ i, (R i).center = (fun e : Empty => e.elim) i) ∧
      (∀ i, range (R i).F ⊆
        {x : P | ‖(x : E4)‖ < 3 * ‖(((fun e : Empty => e.elim) i) : E4)‖}) ∧
      (∀ i j, i ≠ j → Disjoint (range (R i).F) (range (R j).F)) ∧
      LocallyFinite (fun i => range (R i).F) := by
  simpa using exists_regular_ray_family (fun e : Empty => e.elim)
    (fun _ _ => Set.finite_empty.subset (by intro i; exact i.elim))
    (fun i => i.elim)

/-- The first standard coordinate direction in `E⁴`. -/
def e0 : P :=
  ⟨EuclideanSpace.single 0 (1 : ℝ), by
    intro h
    have hh := congrArg (fun x : E4 => x 0) h
    simp at hh⟩

/-- The second standard coordinate direction in `E⁴`. -/
def e1 : P :=
  ⟨EuclideanSpace.single 1 (1 : ℝ), by
    intro h
    have hh := congrArg (fun x : E4 => x 1) h
    simp at hh⟩

/-- Two genuinely different positive directions, indexed by `Fin 2`. -/
def twoPoint : Fin 2 → P := Fin.cases e0 (fun _ => e1)

theorem twoPoint_zero : twoPoint 0 = e0 := rfl

theorem twoPoint_one : twoPoint 1 = e1 := rfl

theorem e0_ne_pos_smul_e1 (a : ℝ) : (e0 : E4) ≠ a • (e1 : E4) := by
  intro h
  have h0 := congrArg (fun x : E4 => x 0) h
  simp [e0, e1] at h0

theorem e1_ne_pos_smul_e0 (a : ℝ) : (e1 : E4) ≠ a • (e0 : E4) := by
  intro h
  have h1 := congrArg (fun x : E4 => x 1) h
  simp [e0, e1] at h1

/-- The two coordinate directions are not positive multiples of each other. -/
theorem twoPoint_separated (i j : Fin 2) (hij : i ≠ j) (a : ℝ) (_ha : 0 < a) :
    (twoPoint i : E4) ≠ a • (twoPoint j : E4) := by
  intro h
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact e0_ne_pos_smul_e1 a (by simpa [twoPoint_zero, twoPoint_one] using h)
  · exact e1_ne_pos_smul_e0 a (by simpa [twoPoint_zero, twoPoint_one] using h)
  · exact absurd rfl hij

/-- Actual two-chart output with distinct coordinate directions; all structural clauses
are retained, so this is a genuine (finite) instance of the generic theorem. -/
theorem fin_two_nonvacuous :
    ∃ R : Fin 2 → RegularRayChart P 3,
      (∀ i, (R i).center = twoPoint i) ∧
      (∀ i, range (R i).F ⊆
        {x : P | ‖(x : E4)‖ < 3 * ‖(twoPoint i : E4)‖}) ∧
      (∀ i j, i ≠ j → Disjoint (range (R i).F) (range (R j).F)) ∧
      LocallyFinite (fun i => range (R i).F) :=
  exists_regular_ray_family twoPoint
    (fun _ _ => Set.toFinite _) twoPoint_separated

/-- The anchored two-chart family populates the same literal structure. -/
theorem fin_two_anchored_nonvacuous :
    ∃ A : LashofTubeAssembly.AnchoredFlatChartFamily P 3 (Fin 2),
      (∀ i, A.p i = twoPoint i) ∧
      (∀ i, A.U i ⊆ {x : P | ‖(x : E4)‖ < 3 * ‖(twoPoint i : E4)‖}) ∧
      (∀ i j, i ≠ j → Disjoint (A.U i) (A.U j)) ∧ LocallyFinite A.U :=
  exists_anchored_family twoPoint
    (fun _ _ => Set.toFinite _) twoPoint_separated

end GenericPuncturedRayFamily
