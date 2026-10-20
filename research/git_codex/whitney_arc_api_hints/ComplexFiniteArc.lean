import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Path
import Mathlib.Geometry.Manifold.Instances.Sphere

/-! The elementary parabolic family and bad-parameter calculation below are reused from
`research/core_reembedding/FiniteObstacleExitArc.lean` (lines 14–31 and 129–143).
The finite-set corollary only removes that source's extra disk-exit requirements. -/

noncomputable section
namespace WhitneyArcHints
open Set Metric

def coefficient (c t : ℝ) : ℂ := (t : ℂ) + (c * t * (1 - t) : ℝ) * Complex.I
def arc (p q : ℂ) (c t : ℝ) : ℂ := p + coefficient c t * (q - p)

@[simp] theorem coefficient_re (c t : ℝ) : (coefficient c t).re = t := by
  simp [coefficient]
@[simp] theorem coefficient_im (c t : ℝ) : (coefficient c t).im = c * t * (1 - t) := by
  simp [coefficient]
@[simp] theorem arc_zero (p q : ℂ) (c : ℝ) : arc p q c 0 = p := by simp [arc, coefficient]
@[simp] theorem arc_one (p q : ℂ) (c : ℝ) : arc p q c 1 = q := by simp [arc, coefficient]

theorem continuous_arc (p q : ℂ) (c : ℝ) : Continuous (arc p q c) := by
  unfold arc coefficient
  fun_prop

theorem arc_injective {p q : ℂ} (hpq : q - p ≠ 0) (c : ℝ) :
    Function.Injective (arc p q c) := by
  intro s t h
  have hc := mul_right_cancel₀ hpq (add_left_cancel h)
  simpa only [coefficient_re] using congrArg Complex.re hc

def badParameter (p q b : ℂ) : ℝ :=
  ((b - p) / (q - p)).im / (((b - p) / (q - p)).re * (1 - ((b - p) / (q - p)).re))

theorem bend_eq_bad_of_hit {p q b : ℂ} (hpq : q - p ≠ 0) {c t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (h : arc p q c t = b) : c = badParameter p q b := by
  have he : (b - p) / (q - p) = coefficient c t := by
    rw [← h]
    simp [arc, hpq]
  unfold badParameter
  rw [he, coefficient_re, coefficient_im]
  have ht0 : t ≠ 0 := ne_of_gt ht.1
  have ht1 : 1 - t ≠ 0 := ne_of_gt (sub_pos.mpr ht.2)
  field_simp

theorem exists_injective_path_avoiding_finite (B : Set ℂ) (hB : B.Finite)
    {p q : ℂ} (hp : p ∉ B) (hq : q ∉ B) (hpq : p ≠ q) :
    ∃ γ : Path p q, Function.Injective γ ∧ ∀ t, γ t ∉ B := by
  have hqp : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  obtain ⟨c, hc⟩ := (hB.image (badParameter p q)).exists_notMem
  let γ : Path p q :=
    { toFun := fun t => arc p q c t
      continuous_toFun := (continuous_arc p q c).comp continuous_subtype_val
      source' := arc_zero p q c
      target' := arc_one p q c }
  refine ⟨γ, ?_, ?_⟩
  · exact (arc_injective hqp c).comp Subtype.coe_injective
  · intro t ht
    change arc p q c (t : ℝ) ∈ B at ht
    by_cases ht0 : (t : ℝ) = 0
    · exact hp (by simpa [ht0] using ht)
    by_cases ht1 : (t : ℝ) = 1
    · exact hq (by simpa [ht1] using ht)
    apply hc
    exact ⟨arc p q c t, ht, (bend_eq_bad_of_hit hqp
      ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0), lt_of_le_of_ne t.2.2 ht1⟩ rfl).symm⟩

theorem infinite_unitSphere3 (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Infinite (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  let e := stereographic' 2 v
  have he : Topology.IsOpenEmbedding e.symm := e.symm.isOpenEmbedding (by simp [e])
  exact Infinite.of_injective e.symm he.injective

#print axioms exists_injective_path_avoiding_finite
#print axioms infinite_unitSphere3
end WhitneyArcHints
