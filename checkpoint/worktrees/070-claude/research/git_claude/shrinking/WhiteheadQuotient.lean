import WhiteheadDefining

/-!
# The actual quotient collapsing the standard Whitehead continuum (CL-003-WHQUOTIENT)

For a nonempty closed set `K` of a metric space `X`, the collapse pseudodistance
`collapseDist K x y = min (dist x y) (infDist x K + infDist y K)` satisfies the triangle inequality; the separation
quotient `Collapse K` of `X` with this pseudodistance is a metric space; the projection `collapseMap K` is
1-Lipschitz (hence continuous), surjective, and identifies exactly the points of `K`:
`collapseMap K x = collapseMap K y ↔ x = y ∨ (x ∈ K ∧ y ∈ K)`.

At `K = whiteheadContinuum` (compact and nonempty, `WhiteheadDefining.lean`, `cd036f85`) this is an actual map
`whQuotMap : Ambient → WhQuot` with the exact collapse law, and the compiled `definingSequenceData_wStage`,
`shrinkableRel_wStage` apply to it: `ShrinkableRel whQuotMap relPlane`, with no hypothesis left.

Not claimed: a near-homeomorphism (`Ambient` is not compact); the ramified design's quotient.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead

open Set Metric Topology Function

section Collapse

variable {X : Type*} [MetricSpace X] (K : Set X)

/-- **The collapse pseudodistance** of `K`. -/
def collapseDist (x y : X) : ℝ := min (dist x y) (infDist x K + infDist y K)

theorem collapseDist_self (x : X) : collapseDist K x x = 0 := by
  unfold collapseDist
  rw [dist_self]
  exact min_eq_left (add_nonneg infDist_nonneg infDist_nonneg)

theorem collapseDist_comm (x y : X) : collapseDist K x y = collapseDist K y x := by
  unfold collapseDist
  rw [dist_comm, add_comm]

theorem collapseDist_triangle (x y z : X) :
    collapseDist K x z ≤ collapseDist K x y + collapseDist K y z := by
  unfold collapseDist
  have hxy : infDist x K ≤ infDist y K + dist x y := infDist_le_infDist_add_dist
  have hzy : infDist z K ≤ infDist y K + dist z y := infDist_le_infDist_add_dist
  have htri := dist_triangle x y z
  have hy0 : 0 ≤ infDist y K := infDist_nonneg
  rw [dist_comm z y] at hzy
  rcases min_choice (dist x y) (infDist x K + infDist y K) with h1 | h1 <;>
  rcases min_choice (dist y z) (infDist y K + infDist z K) with h2 | h2 <;>
  rw [h1, h2]
  · exact (min_le_left _ _).trans htri
  · exact (min_le_right _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

theorem collapseDist_le (x y : X) : collapseDist K x y ≤ dist x y := min_le_left _ _

/-- The space `X` carrying the collapse pseudodistance of `K`. -/
def CollapsePre (_K : Set X) : Type _ := X

instance : PseudoMetricSpace (CollapsePre K) where
  dist := @collapseDist X _ K
  dist_self := @collapseDist_self X _ K
  dist_comm := @collapseDist_comm X _ K
  dist_triangle := @collapseDist_triangle X _ K

/-- The identity of `X`, into the space with the collapse pseudodistance. -/
def toPre (x : X) : CollapsePre K := x

/-- **The collapse space** `X / K`: the separation quotient of the collapse pseudodistance. -/
abbrev Collapse : Type _ := SeparationQuotient (CollapsePre K)

/-- **The collapse map** `X → X / K`. -/
def collapseMap (x : X) : Collapse K := SeparationQuotient.mk (toPre K x)

theorem dist_collapseMap (x y : X) : dist (collapseMap K x) (collapseMap K y) = collapseDist K x y := rfl

theorem lipschitzWith_collapseMap : LipschitzWith 1 (collapseMap K) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_collapseMap, NNReal.coe_one, one_mul]
    exact collapseDist_le K x y

theorem continuous_collapseMap : Continuous (collapseMap K) := (lipschitzWith_collapseMap K).continuous

theorem surjective_collapseMap : Surjective (collapseMap K) := fun y => by
  obtain ⟨x, hx⟩ := SeparationQuotient.surjective_mk y
  exact ⟨x, hx⟩

/-- **The fibres of the collapse map**: exactly the points and `K`. -/
theorem collapseMap_eq_iff (hK : IsClosed K) (hne : K.Nonempty) (x y : X) :
    collapseMap K x = collapseMap K y ↔ x = y ∨ (x ∈ K ∧ y ∈ K) := by
  unfold collapseMap
  rw [SeparationQuotient.mk_eq_mk, Metric.inseparable_iff]
  show collapseDist K x y = 0 ↔ _
  unfold collapseDist
  have hx0 : 0 ≤ infDist x K := infDist_nonneg
  have hy0 : 0 ≤ infDist y K := infDist_nonneg
  constructor
  · intro h
    rcases min_choice (dist x y) (infDist x K + infDist y K) with h1 | h1
    · rw [h1] at h
      exact Or.inl (dist_eq_zero.1 h)
    · rw [h1] at h
      exact Or.inr ⟨(hK.mem_iff_infDist_zero hne).2 (by linarith), (hK.mem_iff_infDist_zero hne).2 (by linarith)⟩
  · rintro (rfl | ⟨hx, hy⟩)
    · rw [dist_self]
      exact min_eq_left (add_nonneg hx0 hy0)
    · rw [(hK.mem_iff_infDist_zero hne).1 hx, (hK.mem_iff_infDist_zero hne).1 hy, add_zero]
      exact min_eq_right dist_nonneg

end Collapse

/-! ### The standard Whitehead continuum -/

/-- The actual quotient space `Ambient / whiteheadContinuum`. -/
abbrev WhQuot : Type := Collapse whiteheadContinuum

/-- **The actual quotient map** collapsing the standard Whitehead continuum. -/
def whQuotMap : Ambient → WhQuot := collapseMap whiteheadContinuum

theorem continuous_whQuotMap : Continuous whQuotMap := continuous_collapseMap _

theorem surjective_whQuotMap : Surjective whQuotMap := surjective_collapseMap _

theorem whQuotMap_eq_iff (x y : Ambient) :
    whQuotMap x = whQuotMap y ↔ x = y ∨ (x ∈ whiteheadContinuum ∧ y ∈ whiteheadContinuum) :=
  collapseMap_eq_iff _ isCompact_whiteheadContinuum.isClosed whiteheadContinuum_nonempty x y

/-- The defining-sequence data, for the actual quotient map. -/
theorem definingSequenceData_whQuotMap : Poincare4D.BingShrinking.DefiningSequenceData whQuotMap wStage :=
  definingSequenceData_wStage whQuotMap continuous_whQuotMap whQuotMap_eq_iff

/-- **The actual collapse of the standard Whitehead continuum is relatively shrinkable** (fixing `relPlane`). -/
theorem shrinkableRel_whQuotMap : Poincare4D.BingShrinking.ShrinkableRel whQuotMap relPlane :=
  shrinkableRel_wStage whQuotMap continuous_whQuotMap whQuotMap_eq_iff

#print axioms Poincare4D.BingShrinking.Whitehead.whQuotMap_eq_iff
#print axioms Poincare4D.BingShrinking.Whitehead.definingSequenceData_whQuotMap
#print axioms Poincare4D.BingShrinking.Whitehead.shrinkableRel_whQuotMap

end Poincare4D.BingShrinking.Whitehead
