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

private def radius (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

private theorem radius_pos (n : ℕ) : 0 < radius n := by
  unfold radius
  positivity

private theorem radius_le_one (n : ℕ) : radius n ≤ 1 := by
  rw [radius, inv_eq_one_div]
  apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
  have := Nat.cast_nonneg (α := ℝ) n
  linarith

/-- An explicit infinite configuration with genuinely different positive directions. -/
def calibrationPoint (n : ℕ) : P :=
  ⟨radius n • EuclideanSpace.single 0 1 + (radius n)^2 • EuclideanSpace.single 1 1,
    by
      intro h
      have hh := congrArg (fun x : E4 => x 0) h
      have hn := radius_pos n
      simp at hh
      linarith⟩

private theorem calibration_norm_le (n : ℕ) :
    ‖(calibrationPoint n : E4)‖ ≤ 2 * radius n := by
  have hle := norm_add_le (radius n • (EuclideanSpace.single 0 1 : E4))
    ((radius n)^2 • (EuclideanSpace.single 1 1 : E4))
  have hr := radius_pos n
  have hr1 := radius_le_one n
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hr, abs_of_nonneg (sq_nonneg _),
    EuclideanSpace.norm_single, Real.norm_one, mul_one] at hle
  change ‖radius n • EuclideanSpace.single 0 1 +
    (radius n)^2 • EuclideanSpace.single 1 1‖ ≤ 2 * radius n
  nlinarith

private theorem calibration_finite (ε : ℝ) (hε : 0 < ε) :
    {n : ℕ | ε ≤ ‖(calibrationPoint n : E4)‖}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  apply (Set.finite_Iio N).subset
  intro n hn
  have hn' : ε ≤ 2 / ((n : ℝ) + 1) := by
    simpa only [radius, div_eq_mul_inv] using le_trans hn (calibration_norm_le n)
  have hmul := (le_div_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mp hn'
  have hNmul := (div_lt_iff₀ hε).mp hN
  change n < N
  by_contra h
  have hc : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_not_gt h
  have hm := mul_le_mul_of_nonneg_right hc hε.le
  nlinarith

private theorem calibration_separated (i j : ℕ) (hij : i ≠ j)
    (a : ℝ) (_ha : 0 < a) :
    (calibrationPoint i : E4) ≠ a • (calibrationPoint j : E4) := by
  intro h
  have h0 := congrArg (fun x : E4 => x 0) h
  have h1 := congrArg (fun x : E4 => x 1) h
  simp [calibrationPoint] at h0 h1
  have hm := congrArg (fun x : ℝ => x * radius j) h0
  have hp : radius i * (radius i - radius j) = 0 := by nlinarith
  have hr : radius i = radius j :=
    sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left (ne_of_gt (radius_pos i)))
  have he : (i : ℝ) + 1 = (j : ℝ) + 1 := inv_injective hr
  have hcast : (i : ℝ) = (j : ℝ) := by linarith
  exact hij (Nat.cast_injective hcast)

/-- Every one of the infinitely many explicit original centers lies in its own
nonempty corridor; all whole stems and all disjoint closures are retained. -/
theorem infinite_calibration :
    ∃ O : ℕ → Set P,
      (∀ n, calibrationPoint n ∈ O n) ∧
      (∀ n, IsOpen (O n)) ∧ (∀ n, stem (calibrationPoint n) ⊆ O n) ∧
      (∀ n, closure (O n) ⊆
        {x : P | ‖(x : E4)‖ < 3 * ‖(calibrationPoint n : E4)‖}) ∧
      (∀ i j, i ≠ j → Disjoint (closure (O i)) (closure (O j))) ∧
      LocallyFinite O := by
  obtain ⟨O, ho, hs, hc, hd, hl⟩ :=
    exists_controlled_corridors calibrationPoint calibration_finite calibration_separated
  exact ⟨O, fun n => hs n (center_mem_stem _), ho, hs, hc, hd, hl⟩

end PuncturedRadialStemFamily
