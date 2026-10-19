import DS003CorridorsReview
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Actual closed, disjoint, locally finite radial stems in punctured E4,
and controlled open corridors produced from the ORIGINAL radial configuration. -/
noncomputable section
set_option autoImplicit false
namespace PuncturedRadialStemFamily
open Set Topology
abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev P := ({0}ᶜ : Set E4)

def stem (q : P) : Set P :=
  {x | ∃ t : ℝ, 0 < t ∧ t ≤ 2 ∧ (x : E4) = t • (q : E4)}

/-- Every original center belongs to its actual nonempty stem. -/
theorem center_mem_stem (q : P) : q ∈ stem q := by
  exact ⟨1, by norm_num, by norm_num, by simp⟩

/-- The deleted zero is the only missing endpoint of a compact segment.
Closedness is asserted in P, never in E4 including zero. -/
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

theorem disjoint_stems (q r : P)
    (hsep : ∀ a : ℝ, 0 < a → (q : E4) ≠ a • (r : E4)) :
    Disjoint (stem q) (stem r) := by
  rw [Set.disjoint_left]
  rintro x ⟨t, ht, ht2, hx⟩ ⟨u, hu, hu2, hy⟩
  apply hsep (t⁻¹ * u) (mul_pos (inv_pos.mpr ht) hu)
  have he := congrArg (fun z : E4 => t⁻¹ • z) (hx.symm.trans hy)
  simpa [smul_smul, ne_of_gt ht] using he

/-- The only possible accumulation of these shrinking stems is the DELETED zero. -/
theorem locallyFinite_stems (q : ℕ → P)
    (hfinite : ∀ ε : ℝ, 0 < ε → {n : ℕ | ε ≤ ‖(q n : E4)‖}.Finite) :
    LocallyFinite (fun n => stem (q n)) := by
  intro x
  have hx : 0 < ‖(x : E4)‖ := norm_pos_iff.mpr x.property
  let U : Set P := {y | ‖(x : E4)‖ / 2 < ‖(y : E4)‖}
  have hU : IsOpen U :=
    isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val)
  refine ⟨U, hU.mem_nhds (by change ‖(x : E4)‖ / 2 < ‖(x : E4)‖; linarith),
    (hfinite (‖(x : E4)‖ / 4) (by positivity)).subset ?_⟩
  rintro n ⟨y, ⟨t, ht, ht2, hy⟩, hyU⟩
  change ‖(x : E4)‖ / 4 ≤ ‖(q n : E4)‖
  have hynorm : ‖(y : E4)‖ ≤ 2 * ‖(q n : E4)‖ := by
    rw [hy, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    exact mul_le_mul_of_nonneg_right ht2 (norm_nonneg _)
  change ‖(x : E4)‖ / 2 < ‖(y : E4)‖ at hyU
  linarith

/-- Actual controlled corridors from only the original radial points and their
puncture-convergence/separation conditions. No stem closedness, local finiteness,
or desired-corridor certificate is supplied as an input. -/
theorem exists_controlled_corridors (q : ℕ → P)
    (hfinite : ∀ ε : ℝ, 0 < ε → {n : ℕ | ε ≤ ‖(q n : E4)‖}.Finite)
    (hsep : ∀ i j : ℕ, i ≠ j → ∀ a : ℝ, 0 < a →
      (q i : E4) ≠ a • (q j : E4)) :
    ∃ O : ℕ → Set P,
      (∀ n, IsOpen (O n)) ∧ (∀ n, stem (q n) ⊆ O n) ∧
      (∀ n, closure (O n) ⊆ {x : P | ‖(x : E4)‖ < 3 * ‖(q n : E4)‖}) ∧
      (∀ i j, i ≠ j → Disjoint (closure (O i)) (closure (O j))) ∧
      LocallyFinite O := by
  apply DisjointCorridors.exists_locallyFinite_disjoint_open_thickenings
    (fun n => stem (q n)) (fun n => {x : P | ‖(x : E4)‖ < 3 * ‖(q n : E4)‖})
    (fun n => isClosed_stem (q n)) (locallyFinite_stems q hfinite)
    (fun i j hij => disjoint_stems (q i) (q j) (hsep i j hij))
    (fun n => isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const)
  intro n x hx
  obtain ⟨t, ht, ht2, hxt⟩ := hx
  change ‖(x : E4)‖ < 3 * ‖(q n : E4)‖
  rw [hxt, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  have hq : 0 < ‖(q n : E4)‖ := norm_pos_iff.mpr (q n).property
  nlinarith

end PuncturedRadialStemFamily
