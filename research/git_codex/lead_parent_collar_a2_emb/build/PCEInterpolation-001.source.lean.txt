import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

noncomputable section
set_option autoImplicit false
open Filter Topology
namespace Poincare4D.ParentCollarLead.PCE

/-- A bounded interpolation weight preserves continuity where its branches agree.
The weight itself may be discontinuous at the point. -/
theorem continuousAt_bounded_interpolation
    {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b : X → V} {w : X → ℝ} {x₀ : X}
    (ha : ContinuousAt a x₀) (hb : ContinuousAt b x₀)
    (heq : b x₀ = a x₀) (hw : ∀ x, ‖w x‖ ≤ 1) :
    ContinuousAt (fun x => a x + w x • (b x - a x)) x₀ := by
  have hd : Tendsto (fun x => b x - a x) (𝓝 x₀) (𝓝 (0 : V)) := by
    simpa only [heq, sub_self] using (hb.tendsto.sub ha.tendsto)
  have hnorm : Tendsto (fun x => ‖b x - a x‖) (𝓝 x₀) (𝓝 (0 : ℝ)) := by
    simpa only [norm_zero] using hd.norm
  have hbound : ∀ x, ‖w x • (b x - a x)‖ ≤ ‖b x - a x‖ := by
    intro x
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right (hw x) (norm_nonneg _)).trans_eq (one_mul _)
  have hnormzero : Tendsto (fun x => ‖w x • (b x - a x)‖) (𝓝 x₀) (𝓝 (0 : ℝ)) :=
    squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
      (Eventually.of_forall hbound) hnorm
  have hz : Tendsto (fun x => w x • (b x - a x)) (𝓝 x₀) (𝓝 (0 : V)) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hnormzero
  have hsum : Tendsto (fun x => a x + w x • (b x - a x)) (𝓝 x₀) (𝓝 (a x₀)) := by
    simpa only [add_zero] using ha.tendsto.add hz
  simpa only [ContinuousAt, heq, sub_self, smul_zero, add_zero] using hsum

/-- The same limit applies along a closed phase piece or the closed parent side. -/
theorem continuousWithinAt_bounded_interpolation
    {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Set X} {a b : X → V} {w : X → ℝ} {x₀ : X} (hx₀ : x₀ ∈ s)
    (ha : ContinuousWithinAt a s x₀) (hb : ContinuousWithinAt b s x₀)
    (heq : b x₀ = a x₀) (hw : ∀ x ∈ s, ‖w x‖ ≤ 1) :
    ContinuousWithinAt (fun x => a x + w x • (b x - a x)) s x₀ := by
  apply (continuousWithinAt_iff_continuousAt_domRestrict _ hx₀).mpr
  exact continuousAt_bounded_interpolation
    ((continuousWithinAt_iff_continuousAt_domRestrict a hx₀).mp ha)
    ((continuousWithinAt_iff_continuousAt_domRestrict b hx₀).mp hb)
    heq (fun x => hw x.val x.property)

end Poincare4D.ParentCollarLead.PCE
