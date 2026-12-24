/-
DS020 --- original point end data and countability.

Original data: a metric, compact, charted space `M` with an original point
`p : M`, the original puncture `P p = {p}ᶜ`, an arbitrary index type `ι`
(no countability and no nonemptiness assumed) and an original function
`f : ι → P p` whose singleton family is locally finite.

The actual chart `u : E4 → M` is obtained from the frozen primitive
`Poincare4D.PunctureRaySeedPrimitive.exists_point_chart`; it is an open
embedding with `u 0 = p`.  Reusing DS013's `isCompact_complement_image_ball`
and `finite_bad_centers` (copied byte-for-byte and compiled as a local
reference), we prove for every `R > 0`:

* the original puncture end `{x : P p | (x : M) ∈ u '' ball 0 R}` is open and
  nonempty;
* its complement in the original puncture is compact;
* the original bad index set `{i | (f i : M) ∉ u '' ball 0 R}` is finite.

Separately, the locally finite singleton family on the original puncture
yields `Countable ι`.  The only topological input needed is
`SigmaCompactSpace (P p)`, derived from compactness of `M` and openness of the
puncture via the existing locally-compact/second-countable instance, not
assumed.

The combined terminal returns the actual chart, the end control at the
original `p`, and countability of the original index type.  Empty and `Fin 2`
specialisations are included.  No properness, chart-family transport, radial
family or `Ψ` object is created here.
-/
import Submission.P4D.Port436
import Submission.P4D.PunctureRaySeedPrimitive
import Submission.P4D.EndCenterControl
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Data.Set.Countable

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Metric Topology

namespace OriginalPointEndData

/-- The ambient Euclidean four-space of the original chart. -/
abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace E4 M]

/-- The original puncture of the original point `p`. -/
def P (p : M) : Set M := {p}ᶜ

/-- The original puncture is open in the original compact metric manifold. -/
theorem isOpen_P (p : M) : IsOpen (P p) :=
  isClosed_singleton.isOpen_compl

/-- The actual chart, reusing the frozen primitive.  The chart is a genuine
open embedding of the whole ambient `E4` and sends `0` to the original `p`. -/
theorem exists_chart (p : M) :
    ∃ u : E4 → M, IsOpenEmbedding u ∧ u 0 = p :=
  Poincare4D.PunctureRaySeedPrimitive.exists_point_chart p

/-- `SigmaCompactSpace` of the original puncture.  It is derived, not assumed:
`M` is compact hence locally compact and sigma compact (hence second
countable as a metric space); the open puncture is locally compact and a
subspace of a second countable space, so the existing instance
`sigmaCompactSpace_of_locallyCompact_secondCountable` applies. -/
theorem sigmaCompactSpace_P (p : M) : SigmaCompactSpace (P p) := by
  haveI : LocallyCompactSpace (P p) := (isOpen_P p).locallyCompactSpace
  haveI : SecondCountableTopology (P p) := inferInstance
  exact inferInstance

/-- Countability of an arbitrary original index type from local finiteness of
the original singleton family.  This is Mathlib's
`LocallyFinite.countable_univ` applied to the derived sigma compactness of the
original puncture. -/
theorem countable_of_locallyFinite_singletons (p : M) {ι : Type*}
    (f : ι → P p)
    (hLF : LocallyFinite (fun i => ({f i} : Set (P p)))) :
    Countable ι := by
  haveI := sigmaCompactSpace_P p
  exact Set.countable_univ_iff.mp
    (hLF.countable_univ (fun i => ⟨f i, mem_singleton (f i)⟩))

/-- For every positive radius, the original puncture end cut out by the actual
chart image of the open radius ball is open in the original puncture. -/
theorem isOpen_P_image_ball (p : M) (u : E4 → M)
    (hu : IsOpenEmbedding u) (R : ℝ) :
    IsOpen {x : P p | (x : M) ∈ u '' ball (0 : E4) R} := by
  have h : IsOpen (Subtype.val ⁻¹' (u '' ball (0 : E4) R) : Set (P p)) :=
    (hu.isOpenMap _ isOpen_ball).preimage continuous_subtype_val
  change IsOpen (Subtype.val ⁻¹' (u '' ball (0 : E4) R) : Set (P p))
  exact h

/-- For every positive radius the original puncture end is nonempty: the chart
image of a sufficiently small nonzero vector is an original punctured point. -/
theorem nonempty_P_image_ball (p : M) (u : E4 → M)
    (hu : IsOpenEmbedding u) (hu0 : u 0 = p) {R : ℝ} (hR : 0 < R) :
    ({x : P p | (x : M) ∈ u '' ball (0 : E4) R}).Nonempty := by
  obtain ⟨y, hy0⟩ := exists_ne (0 : E4)
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have hc : 0 < R / (2 * ‖y‖) := by positivity
  let x : E4 := (R / (2 * ‖y‖)) • y
  have hx0 : x ≠ 0 := smul_ne_zero hc.ne' hy0
  have hxn : ‖x‖ = R / 2 := by
    dsimp only [x]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    field_simp
  have hxb : x ∈ ball (0 : E4) R := by
    rw [mem_ball_zero_iff, hxn]
    linarith
  refine ⟨⟨u x, ?_⟩, ?_⟩
  · intro h
    exact hx0 (hu.injective (h.trans hu0.symm))
  · exact ⟨x, hxb, rfl⟩

/-- The complement, inside the original puncture, of the actual chart image of
the open radius ball is compact.  This is DS013's producer after transporting
`u 0 = p` transparently. -/
theorem isCompact_complement_P_image_ball (p : M) (u : E4 → M)
    (hu : IsOpenEmbedding u) (hu0 : u 0 = p) {R : ℝ} (hR : 0 < R) :
    IsCompact {x : P p | (x : M) ∉ u '' ball (0 : E4) R} := by
  subst p
  exact DSEndCenterControl.isCompact_complement_image_ball u hu R hR

/-- For every positive radius only finitely many original centers lie outside
the actual chart image of the open radius ball.  This is DS013's
`finite_bad_centers` after transporting `u 0 = p` transparently. -/
theorem finite_bad_centers (p : M) (u : E4 → M)
    (hu : IsOpenEmbedding u) (hu0 : u 0 = p) {ι : Type*}
    (f : ι → P p)
    (hLF : LocallyFinite (fun i => ({f i} : Set (P p))))
    {R : ℝ} (hR : 0 < R) :
    {i : ι | (f i : M) ∉ u '' ball (0 : E4) R}.Finite := by
  subst p
  exact DSEndCenterControl.finite_bad_centers u hu f hLF R hR

/-- All controls at the original `p` for a fixed actual chart. -/
theorem controls (p : M) (u : E4 → M)
    (hu : IsOpenEmbedding u) (hu0 : u 0 = p) {ι : Type*}
    (f : ι → P p)
    (hLF : LocallyFinite (fun i => ({f i} : Set (P p)))) :
    ∀ R : ℝ, 0 < R →
      IsOpen {x : P p | (x : M) ∈ u '' ball (0 : E4) R} ∧
      ({x : P p | (x : M) ∈ u '' ball (0 : E4) R}).Nonempty ∧
      IsCompact {x : P p | (x : M) ∉ u '' ball (0 : E4) R} ∧
      {i : ι | (f i : M) ∉ u '' ball (0 : E4) R}.Finite := by
  intro R hR
  exact ⟨isOpen_P_image_ball p u hu R,
    nonempty_P_image_ball p u hu hu0 hR,
    isCompact_complement_P_image_ball p u hu hu0 hR,
    finite_bad_centers p u hu hu0 f hLF hR⟩

/-- Generic combined terminal: an actual chart for the original point, the
original-puncture end control for every positive radius, and countability of
the original index type.  The original point `p` and the original puncture
subtype are retained throughout. -/
theorem exists_point_end_data (p : M) {ι : Type*} (f : ι → P p)
    (hLF : LocallyFinite (fun i => ({f i} : Set (P p)))) :
    ∃ u : E4 → M, IsOpenEmbedding u ∧ u 0 = p ∧
      (∀ R : ℝ, 0 < R →
        IsOpen {x : P p | (x : M) ∈ u '' ball (0 : E4) R} ∧
        ({x : P p | (x : M) ∈ u '' ball (0 : E4) R}).Nonempty ∧
        IsCompact {x : P p | (x : M) ∉ u '' ball (0 : E4) R} ∧
        {i : ι | (f i : M) ∉ u '' ball (0 : E4) R}.Finite) ∧
      Countable ι := by
  obtain ⟨u, hu, hu0⟩ := exists_chart p
  exact ⟨u, hu, hu0, controls p u hu hu0 f hLF,
    countable_of_locallyFinite_singletons p f hLF⟩

/-- The empty original family. -/
def emptyFamily (p : M) : Empty → P p := fun i => i.elim

/-- `Empty` instantiation: the original family over the empty index type is
locally finite, so the combined terminal applies and countability is obtained
from the same locally-finite-singleton argument rather than assumed. -/
theorem empty_instantiation (p : M) :
    ∃ u : E4 → M, IsOpenEmbedding u ∧ u 0 = p ∧
      (∀ R : ℝ, 0 < R →
        IsOpen {x : P p | (x : M) ∈ u '' ball (0 : E4) R} ∧
        ({x : P p | (x : M) ∈ u '' ball (0 : E4) R}).Nonempty ∧
        IsCompact {x : P p | (x : M) ∉ u '' ball (0 : E4) R} ∧
        {i : Empty | (emptyFamily p i : M) ∉ u '' ball (0 : E4) R}.Finite) ∧
      Countable Empty :=
  exists_point_end_data p (emptyFamily p) (locallyFinite_of_finite _)

/-- `Fin 2` instantiation: every family over `Fin 2` is locally finite, so the
combined terminal applies with the original `Fin 2` index type. -/
theorem fin2_instantiation (p : M) (f : Fin 2 → P p) :
    ∃ u : E4 → M, IsOpenEmbedding u ∧ u 0 = p ∧
      (∀ R : ℝ, 0 < R →
        IsOpen {x : P p | (x : M) ∈ u '' ball (0 : E4) R} ∧
        ({x : P p | (x : M) ∈ u '' ball (0 : E4) R}).Nonempty ∧
        IsCompact {x : P p | (x : M) ∉ u '' ball (0 : E4) R} ∧
        {i : Fin 2 | (f i : M) ∉ u '' ball (0 : E4) R}.Finite) ∧
      Countable (Fin 2) :=
  exists_point_end_data p f (locallyFinite_of_finite _)

end OriginalPointEndData
