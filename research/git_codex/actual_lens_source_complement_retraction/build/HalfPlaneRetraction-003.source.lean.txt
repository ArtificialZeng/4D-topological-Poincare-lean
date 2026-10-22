import LensRetractionTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualLensSourceComplementRetraction
open Set Topology
open scoped Classical
open ActualThreeSideFrameExtension SquareThreeSideStraightening

abbrev HalfPlane : Set (ℝ × ℝ) := {q | 0 ≤ q.2}
def outside : Set (ℝ × ℝ) := {q | q.1 ≤ 0 ∨ 1 ≤ q.1 ∨ 2 ≤ q.2}
def innerPoint (q : ℝ × ℝ) : ℝ × ℝ := unscale (foot (straighten (scale q)).1)
def halfPoint (q : HalfPlane) : ℝ × ℝ :=
  if q.val ∈ Rectangle then innerPoint q.val else q.val

theorem continuous_innerPoint : Continuous innerPoint := by
  unfold innerPoint unscale foot scale
  fun_prop

theorem rectangle_outside_sides {q : ℝ × ℝ} (hR : q ∈ Rectangle) (hO : q ∈ outside) :
    (⟨q, hR⟩ : Rectangle) ∈ ThreeSides := by
  rcases hO with h | h | h
  · exact Or.inl (le_antisymm h hR.1.1)
  · exact Or.inr (Or.inr (le_antisymm hR.1.2 h))
  · exact Or.inr (Or.inl (le_antisymm hR.2.2 h))

theorem inner_fixed {q : ℝ × ℝ} (hR : q ∈ Rectangle) (hO : q ∈ outside) : innerPoint q = q := by
  have h := congrArg (fun z : Side => z.val.val)
    (retract_fixed ⟨⟨q, hR⟩, rectangle_outside_sides hR hO⟩)
  exact h

theorem not_rectangle_outside (q : HalfPlane) (h : q.val ∉ Rectangle) : q.val ∈ outside := by
  by_contra hn
  change ¬ (q.val.1 ≤ 0 ∨ 1 ≤ q.val.1 ∨ 2 ≤ q.val.2) at hn
  push Not at hn
  exact h ⟨⟨hn.1.le, hn.2.1.le⟩, q.property, hn.2.2.le⟩

theorem halfPoint_fixed (q : HalfPlane) (h : q.val ∈ outside) : halfPoint q = q.val := by
  unfold halfPoint
  split_ifs with hr
  · exact inner_fixed hr h
  · rfl

theorem halfPoint_outside (q : HalfPlane) : halfPoint q ∈ outside := by
  unfold halfPoint
  split_ifs with hr
  · rcases retractPoint_sides ⟨q.val, hr⟩ with h | h | h
    · exact Or.inl h.le
    · exact Or.inr (Or.inr h.ge)
    · exact Or.inr (Or.inl h.ge)
  · exact not_rectangle_outside q hr

theorem isClosed_outside : IsClosed outside := by
  have h0 : IsClosed {q : ℝ × ℝ | q.1 ≤ 0} := isClosed_le continuous_fst continuous_const
  have h1 : IsClosed {q : ℝ × ℝ | 1 ≤ q.1} := isClosed_le continuous_const continuous_fst
  have h2 : IsClosed {q : ℝ × ℝ | 2 ≤ q.2} := isClosed_le continuous_const continuous_snd
  exact h0.union (h1.union h2)

theorem continuous_halfPoint : Continuous halfPoint := by
  let A : Set HalfPlane := {q | q.val ∈ Rectangle}
  let B : Set HalfPlane := {q | q.val ∈ outside}
  have hA : IsClosed A := (isClosed_Icc.prod isClosed_Icc).preimage continuous_subtype_val
  have hB : IsClosed B := isClosed_outside.preimage continuous_subtype_val
  have hc : A ∪ B = univ := by
    ext q
    simp only [mem_union, mem_univ, iff_true]
    by_cases h : q.val ∈ Rectangle
    · exact Or.inl h
    · exact Or.inr (not_rectangle_outside q h)
  have ha : ContinuousOn halfPoint A := by
    apply (continuous_innerPoint.comp continuous_subtype_val).continuousOn.congr
    intro q hq
    change q.val ∈ Rectangle at hq
    simp only [halfPoint, ite_eq_left hq, Function.comp_apply]
  have hb : ContinuousOn halfPoint B := by
    apply continuous_subtype_val.continuousOn.congr
    intro q hq
    exact halfPoint_fixed q hq
  rw [← continuousOn_univ, ← hc]
  exact ha.union_of_isClosed hb hA hB

end Poincare4D.ActualLensSourceComplementRetraction
