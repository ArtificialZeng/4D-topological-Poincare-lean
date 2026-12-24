import Submission.P4D.Port436
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Tactic.Linarith

set_option autoImplicit true
set_option maxHeartbeats 8000000


set_option autoImplicit false

noncomputable section

/-!
# Pasting homeomorphisms along locally finite closed covers

This file proves a pasting lemma for homeomorphisms: given locally finite closed covers
`A : ι → Set X` and `B : ι → Set Y` and homeomorphisms `e i : A i ≃ₜ B i` that agree (together
with their inverses) on overlaps, the pieces glue to a homeomorphism `X ≃ₜ Y`.

Main results:

* `LocallyFinitePasting.continuous_of_locallyFinite_closed_cover`: a map that is continuous on
  each member of a locally finite closed cover is continuous.
* `LocallyFinitePasting.Homeomorph.ofLocallyFiniteClosedCover`: the pasted homeomorphism.
* `LocallyFinitePasting.Homeomorph.ofLocallyFiniteClosedCover_apply` and
  `LocallyFinitePasting.Homeomorph.ofLocallyFiniteClosedCover_symm_apply`: the pasted map and its
  inverse agree with the given pieces.
* `LocallyFinitePasting.locallyFinite_of_consecutive` and friends: the "slabs"
  `A n = f ⁻¹' Set.Icc n (n + 1)` of a continuous `f : X → ℝ` form a locally finite closed family,
  which covers `X` when `f ≥ 0`.
* `LocallyFinitePasting.exists_homeomorph_of_locallyFinite_closed_covers`: the CL-001 contract
  shape, and `LocallyFinitePasting.nonvacuity_witness`, a genuine instance of all its hypotheses.

Provenance note (CL-001). This file depends on Mathlib only. The pinned reference library already
contains an equivalent statement, `DifferentialGeometry.Topology.Homeomorph.liftClosedCover`
(`stable435/differential-geometry/DifferentialGeometry/Topology/ClosedCover.lean`), which consumers
inside the canonical package may prefer. This Mathlib-only version is kept as the recorded CL-001
deliverable and as an upstream candidate; it is not claimed to be new mathematics.
Intended consumer: Freedman 1982 §10, printed p. 451, gluing the product structures of the chunks
`Z_i` of the proper h-cobordism, and §7/§8 pasting of shrinking homeomorphisms.
-/

open Topology

noncomputable section

namespace LocallyFinitePasting

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {ι : Type*}

/-! ### 1. Continuity from a locally finite closed cover -/

/-- A map that is continuous on every member of a locally finite closed cover is continuous.
(Mathlib proves this as `LocallyFinite.continuous`; here we give the direct argument via closed
preimages.) -/
theorem continuous_of_locallyFinite_closed_cover {A : ι → Set X} (hA : LocallyFinite A)
    (hAc : ∀ i, IsClosed (A i)) (hAu : ⋃ i, A i = Set.univ) {f : X → Y}
    (hf : ∀ i, ContinuousOn f (A i)) : Continuous f := by
  rw [continuous_iff_isClosed]
  intro C hC
  have hpre : f ⁻¹' C = ⋃ i, (A i ∩ f ⁻¹' C) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := Set.iUnion_eq_univ_iff.1 hAu x
      exact Set.mem_iUnion.2 ⟨i, hi, hx⟩
    · intro hx
      obtain ⟨i, -, hx⟩ := Set.mem_iUnion.1 hx
      exact hx
  rw [hpre]
  refine LocallyFinite.isClosed_iUnion ?_ fun i => (hf i).preimage_isClosed_of_isClosed (hAc i) hC
  exact hA.subset fun i => Set.inter_subset_left

/-! ### 2. The pasted homeomorphism -/

section Paste

variable {A : ι → Set X} {B : ι → Set Y}

/-- A chosen index `i` with `x ∈ A i`, for a cover `A` of `X`. -/
def coverIndex (hAu : ⋃ i, A i = Set.univ) (x : X) : ι :=
  Classical.choose (Set.iUnion_eq_univ_iff.1 hAu x)

omit [TopologicalSpace X] in
theorem mem_coverIndex (hAu : ⋃ i, A i = Set.univ) (x : X) : x ∈ A (coverIndex hAu x) :=
  Classical.choose_spec (Set.iUnion_eq_univ_iff.1 hAu x)

/-- The map `X → Y` obtained by pasting the homeomorphisms `e i : A i ≃ₜ B i`: each `x` is sent
through the piece indexed by `coverIndex hAu x`. -/
def pasteMap (hAu : ⋃ i, A i = Set.univ) (e : ∀ i, A i ≃ₜ B i) (x : X) : Y :=
  (e (coverIndex hAu x) ⟨x, mem_coverIndex hAu x⟩ : Y)

/-- Under the compatibility hypothesis, the pasted map agrees with every piece. -/
theorem pasteMap_eq (hAu : ⋃ i, A i = Set.univ) (e : ∀ i, A i ≃ₜ B i)
    (hcompat : ∀ i j (x : X) (hi : x ∈ A i) (hj : x ∈ A j),
      ((e i ⟨x, hi⟩ : B i) : Y) = ((e j ⟨x, hj⟩ : B j) : Y))
    (i : ι) (x : X) (hi : x ∈ A i) : pasteMap hAu e x = ((e i ⟨x, hi⟩ : B i) : Y) :=
  hcompat _ i x (mem_coverIndex hAu x) hi

/-- The pasted map is continuous when the cover is locally finite and closed. -/
theorem continuous_pasteMap (hA : LocallyFinite A) (hAc : ∀ i, IsClosed (A i))
    (hAu : ⋃ i, A i = Set.univ) (e : ∀ i, A i ≃ₜ B i)
    (hcompat : ∀ i j (x : X) (hi : x ∈ A i) (hj : x ∈ A j),
      ((e i ⟨x, hi⟩ : B i) : Y) = ((e j ⟨x, hj⟩ : B j) : Y)) :
    Continuous (pasteMap hAu e) := by
  refine continuous_of_locallyFinite_closed_cover hA hAc hAu fun i => ?_
  rw [continuousOn_iff_continuous_domRestrict]
  have h : (A i).domRestrict (pasteMap hAu e) = fun x : A i => ((e i x : B i) : Y) := by
    funext x
    exact pasteMap_eq hAu e hcompat i x x.2
  rw [h]
  exact continuous_subtype_val.comp (e i).continuous

/-- The pasted inverse is a left inverse of the pasted map. -/
theorem pasteMap_symm_pasteMap (hAu : ⋃ i, A i = Set.univ) (hBu : ⋃ i, B i = Set.univ)
    (e : ∀ i, A i ≃ₜ B i)
    (hcompat' : ∀ i j (y : Y) (hi : y ∈ B i) (hj : y ∈ B j),
      (((e i).symm ⟨y, hi⟩ : A i) : X) = (((e j).symm ⟨y, hj⟩ : A j) : X))
    (x : X) : pasteMap hBu (fun i => (e i).symm) (pasteMap hAu e x) = x := by
  have hx : pasteMap hAu e x ∈ B (coverIndex hAu x) :=
    (e (coverIndex hAu x) ⟨x, mem_coverIndex hAu x⟩).2
  rw [pasteMap_eq hBu (fun i => (e i).symm) hcompat' (coverIndex hAu x) _ hx]
  exact congrArg Subtype.val
    ((e (coverIndex hAu x)).symm_apply_apply ⟨x, mem_coverIndex hAu x⟩)

/-- The pasted inverse is a right inverse of the pasted map. -/
theorem pasteMap_pasteMap_symm (hAu : ⋃ i, A i = Set.univ) (hBu : ⋃ i, B i = Set.univ)
    (e : ∀ i, A i ≃ₜ B i)
    (hcompat : ∀ i j (x : X) (hi : x ∈ A i) (hj : x ∈ A j),
      ((e i ⟨x, hi⟩ : B i) : Y) = ((e j ⟨x, hj⟩ : B j) : Y))
    (y : Y) : pasteMap hAu e (pasteMap hBu (fun i => (e i).symm) y) = y := by
  have hy : pasteMap hBu (fun i => (e i).symm) y ∈ A (coverIndex hBu y) :=
    ((e (coverIndex hBu y)).symm ⟨y, mem_coverIndex hBu y⟩).2
  rw [pasteMap_eq hAu e hcompat (coverIndex hBu y) _ hy]
  exact congrArg Subtype.val
    ((e (coverIndex hBu y)).apply_symm_apply ⟨y, mem_coverIndex hBu y⟩)

/-- **Pasting lemma for homeomorphisms.** Given locally finite closed covers `A` of `X` and `B`
of `Y`, and homeomorphisms `e i : A i ≃ₜ B i` which agree on overlaps (as do their inverses),
the pieces paste to a homeomorphism `X ≃ₜ Y`. -/
def Homeomorph.ofLocallyFiniteClosedCover (hA : LocallyFinite A) (hAc : ∀ i, IsClosed (A i))
    (hAu : ⋃ i, A i = Set.univ) (hB : LocallyFinite B) (hBc : ∀ i, IsClosed (B i))
    (hBu : ⋃ i, B i = Set.univ) (e : ∀ i, A i ≃ₜ B i)
    (hcompat : ∀ i j (x : X) (hi : x ∈ A i) (hj : x ∈ A j),
      ((e i ⟨x, hi⟩ : B i) : Y) = ((e j ⟨x, hj⟩ : B j) : Y))
    (hcompat' : ∀ i j (y : Y) (hi : y ∈ B i) (hj : y ∈ B j),
      (((e i).symm ⟨y, hi⟩ : A i) : X) = (((e j).symm ⟨y, hj⟩ : A j) : X)) :
    X ≃ₜ Y where
  toFun := pasteMap hAu e
  invFun := pasteMap hBu fun i => (e i).symm
  left_inv := pasteMap_symm_pasteMap hAu hBu e hcompat'
  right_inv := pasteMap_pasteMap_symm hAu hBu e hcompat
  continuous_toFun := continuous_pasteMap hA hAc hAu e hcompat
  continuous_invFun := continuous_pasteMap hB hBc hBu (fun i => (e i).symm) hcompat'

/-! ### 3. The pasted homeomorphism agrees with the pieces -/

/-- On `A i`, the pasted homeomorphism is given by `e i`. -/
theorem Homeomorph.ofLocallyFiniteClosedCover_apply {hA : LocallyFinite A}
    {hAc : ∀ i, IsClosed (A i)} {hAu : ⋃ i, A i = Set.univ} {hB : LocallyFinite B}
    {hBc : ∀ i, IsClosed (B i)} {hBu : ⋃ i, B i = Set.univ} {e : ∀ i, A i ≃ₜ B i}
    {hcompat : ∀ i j (x : X) (hi : x ∈ A i) (hj : x ∈ A j),
      ((e i ⟨x, hi⟩ : B i) : Y) = ((e j ⟨x, hj⟩ : B j) : Y)}
    {hcompat' : ∀ i j (y : Y) (hi : y ∈ B i) (hj : y ∈ B j),
      (((e i).symm ⟨y, hi⟩ : A i) : X) = (((e j).symm ⟨y, hj⟩ : A j) : X)}
    (i : ι) (x : X) (hi : x ∈ A i) :
    Homeomorph.ofLocallyFiniteClosedCover hA hAc hAu hB hBc hBu e hcompat hcompat' x =
      ((e i ⟨x, hi⟩ : B i) : Y) :=
  pasteMap_eq hAu e hcompat i x hi

/-- On `B i`, the inverse of the pasted homeomorphism is given by `(e i).symm`. -/
theorem Homeomorph.ofLocallyFiniteClosedCover_symm_apply {hA : LocallyFinite A}
    {hAc : ∀ i, IsClosed (A i)} {hAu : ⋃ i, A i = Set.univ} {hB : LocallyFinite B}
    {hBc : ∀ i, IsClosed (B i)} {hBu : ⋃ i, B i = Set.univ} {e : ∀ i, A i ≃ₜ B i}
    {hcompat : ∀ i j (x : X) (hi : x ∈ A i) (hj : x ∈ A j),
      ((e i ⟨x, hi⟩ : B i) : Y) = ((e j ⟨x, hj⟩ : B j) : Y)}
    {hcompat' : ∀ i j (y : Y) (hi : y ∈ B i) (hj : y ∈ B j),
      (((e i).symm ⟨y, hi⟩ : A i) : X) = (((e j).symm ⟨y, hj⟩ : A j) : X)}
    (i : ι) (y : Y) (hi : y ∈ B i) :
    (Homeomorph.ofLocallyFiniteClosedCover hA hAc hAu hB hBc hBu e hcompat hcompat').symm y =
      (((e i).symm ⟨y, hi⟩ : A i) : X) :=
  pasteMap_eq hBu (fun i => (e i).symm) hcompat' i y hi

end Paste

/-! ### 4. Slabs of a continuous real function -/

section Slabs

/-- The slabs `A n = f ⁻¹' [n, n + 1]` of a continuous `f : X → ℝ` form a locally finite family:
the open set `f ⁻¹' (f x - 1, f x + 1)` meets only slabs with `n ≤ ⌈f x + 1⌉₊`. -/
theorem locallyFinite_of_consecutive {f : X → ℝ} (hf : Continuous f) {A : ℕ → Set X}
    (hA : ∀ n, A n = f ⁻¹' Set.Icc (n : ℝ) (n + 1)) : LocallyFinite A := by
  intro x
  refine ⟨f ⁻¹' Set.Ioo (f x - 1) (f x + 1),
    (isOpen_Ioo.preimage hf).mem_nhds ⟨by linarith, by linarith⟩, ?_⟩
  refine (Set.finite_le_nat ⌈f x + 1⌉₊).subset ?_
  rintro n ⟨z, hzA, hzt⟩
  rw [hA n] at hzA
  simp only [Set.mem_preimage, Set.mem_Icc] at hzA
  simp only [Set.mem_preimage, Set.mem_Ioo] at hzt
  have h1 : (n : ℝ) < f x + 1 := lt_of_le_of_lt hzA.1 hzt.2
  exact (Nat.lt_ceil.2 h1).le

/-- The slabs of a continuous real function are closed. -/
theorem isClosed_of_consecutive {f : X → ℝ} (hf : Continuous f) {A : ℕ → Set X}
    (hA : ∀ n, A n = f ⁻¹' Set.Icc (n : ℝ) (n + 1)) (n : ℕ) : IsClosed (A n) := by
  rw [hA n]
  exact isClosed_Icc.preimage hf

omit [TopologicalSpace X] in
/-- The slabs of a nonnegative real function cover the space. -/
theorem iUnion_eq_univ_of_consecutive {f : X → ℝ} {A : ℕ → Set X}
    (hA : ∀ n, A n = f ⁻¹' Set.Icc (n : ℝ) (n + 1)) (h0 : ∀ x, 0 ≤ f x) :
    ⋃ n, A n = Set.univ := by
  refine Set.iUnion_eq_univ_iff.2 fun x => ⟨⌊f x⌋₊, ?_⟩
  rw [hA]
  exact Set.mem_preimage.2 ⟨Nat.floor_le (h0 x), (Nat.lt_floor_add_one (f x)).le⟩

/-- Bundled form: the slabs of a continuous nonnegative `f : X → ℝ` form a locally finite closed
cover of `X`, i.e. exactly the hypotheses on `A` in `Homeomorph.ofLocallyFiniteClosedCover`. -/
theorem consecutive_slabs_cover {f : X → ℝ} (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x)
    {A : ℕ → Set X} (hA : ∀ n, A n = f ⁻¹' Set.Icc (n : ℝ) (n + 1)) :
    LocallyFinite A ∧ (∀ n, IsClosed (A n)) ∧ ⋃ n, A n = Set.univ :=
  ⟨locallyFinite_of_consecutive hf hA, isClosed_of_consecutive hf hA,
    iUnion_eq_univ_of_consecutive hA h0⟩

end Slabs

/-! ### 5. The CL-001 contract shape and a nonvacuity witness -/

section Contract

/-- **CL-001 exact target shape.** Locally finite closed covers `A` of `X` and `B` of `Y` with
overlap-compatible piecewise homeomorphisms paste to a global homeomorphism agreeing with every
piece, and whose inverse agrees with every inverse piece. Nothing global is assumed. -/
theorem exists_homeomorph_of_locallyFinite_closed_covers (A : ι → Set X) (B : ι → Set Y)
    (hA : LocallyFinite A) (hB : LocallyFinite B)
    (hAc : ∀ i, IsClosed (A i)) (hBc : ∀ i, IsClosed (B i))
    (hAu : ⋃ i, A i = Set.univ) (hBu : ⋃ i, B i = Set.univ)
    (e : ∀ i, A i ≃ₜ B i)
    (hcompat : ∀ i j (x : X) (hi : x ∈ A i) (hj : x ∈ A j),
      ((e i ⟨x, hi⟩ : B i) : Y) = ((e j ⟨x, hj⟩ : B j) : Y))
    (hcompat' : ∀ i j (y : Y) (hi : y ∈ B i) (hj : y ∈ B j),
      (((e i).symm ⟨y, hi⟩ : A i) : X) = (((e j).symm ⟨y, hj⟩ : A j) : X)) :
    ∃ E : X ≃ₜ Y,
      (∀ i (x : A i), E x = e i x) ∧
      (∀ i (y : B i), E.symm y = (e i).symm y) :=
  ⟨Homeomorph.ofLocallyFiniteClosedCover hA hAc hAu hB hBc hBu e hcompat hcompat',
    fun i x => Homeomorph.ofLocallyFiniteClosedCover_apply (hA := hA) (hAc := hAc) (hAu := hAu)
      (hB := hB) (hBc := hBc) (hBu := hBu) (e := e) (hcompat := hcompat) (hcompat' := hcompat')
      i x x.2,
    fun i y => Homeomorph.ofLocallyFiniteClosedCover_symm_apply (hA := hA) (hAc := hAc)
      (hAu := hAu) (hB := hB) (hBc := hBc) (hBu := hBu) (e := e) (hcompat := hcompat)
      (hcompat' := hcompat') i y y.2⟩

/-- The half-line `[0, ∞)`, used only to exhibit a genuine instance of all hypotheses. -/
abbrev HalfLine : Type := {x : ℝ // 0 ≤ x}

/-- The unit slabs `[n, n + 1]` of the half-line. -/
def halfLineSlab (n : ℕ) : Set HalfLine :=
  (fun x : HalfLine => (x : ℝ)) ⁻¹' Set.Icc (n : ℝ) (n + 1)

/-- The slabs of the half-line are a locally finite closed cover. -/
theorem halfLineSlab_cover :
    LocallyFinite halfLineSlab ∧ (∀ n, IsClosed (halfLineSlab n)) ∧
      ⋃ n, halfLineSlab n = Set.univ :=
  consecutive_slabs_cover continuous_subtype_val (fun x => x.2) fun _ => rfl

/-- **Nonvacuity witness for CL-001.** Every hypothesis of
`exists_homeomorph_of_locallyFinite_closed_covers` is satisfiable: the unit slabs of the half-line
with the identity pieces. The conclusion is of course realised by the identity, but the point is
that the hypothesis set is nonempty, so the theorem is not vacuous. -/
theorem nonvacuity_witness :
    ∃ (A B : ℕ → Set HalfLine) (e : ∀ n, A n ≃ₜ B n),
      LocallyFinite A ∧ LocallyFinite B ∧ (∀ n, IsClosed (A n)) ∧ (∀ n, IsClosed (B n)) ∧
      (⋃ n, A n = Set.univ) ∧ (⋃ n, B n = Set.univ) ∧
      (∀ i j (x : HalfLine) (hi : x ∈ A i) (hj : x ∈ A j),
        ((e i ⟨x, hi⟩ : B i) : HalfLine) = ((e j ⟨x, hj⟩ : B j) : HalfLine)) ∧
      (∀ i j (y : HalfLine) (hi : y ∈ B i) (hj : y ∈ B j),
        (((e i).symm ⟨y, hi⟩ : A i) : HalfLine) = (((e j).symm ⟨y, hj⟩ : A j) : HalfLine)) ∧
      ∃ E : HalfLine ≃ₜ HalfLine,
        (∀ i (x : A i), E x = e i x) ∧ (∀ i (y : B i), E.symm y = (e i).symm y) := by
  obtain ⟨hlf, hcl, hun⟩ := halfLineSlab_cover
  refine ⟨halfLineSlab, halfLineSlab, fun n => Homeomorph.refl _, hlf, hlf, hcl, hcl, hun, hun,
    fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, ?_⟩
  exact exists_homeomorph_of_locallyFinite_closed_covers _ _ hlf hlf hcl hcl hun hun _
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)

end Contract

end LocallyFinitePasting

end
