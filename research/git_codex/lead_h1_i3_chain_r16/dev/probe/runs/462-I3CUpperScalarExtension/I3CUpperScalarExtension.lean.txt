import I3CUpperPolarChart
import DifferentialGeometry.Analysis.Calculus.SmoothExtension.BorelHalfLine.Parametric

noncomputable section
set_option autoImplicit false
open Set Function Metric Filter Topology TopologicalSpace
open scoped ContDiff

namespace Poincare4D.H1.Handle.I3C

/-- Extend the scalar read across the boundary in the radial variable, keeping
the original read literally on the closed half rectangle. -/
theorem extend_upper_scalar {f : ℂ → ℝ} (hf : ContDiffOn ℝ ∞ f (closedBall 0 1))
    {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    ∃ (g : ℝ × ℝ → ℝ) (V : Set ℝ), IsOpen V ∧ x ∈ V ∧ V ⊆ Ioo (-1) 1 ∧
      ContDiffOn ℝ ∞ g ((univ : Set ℝ) ×ˢ V) ∧
      EqOn g (f ∘ upperPolar) (Icc 0 (1/4) ×ˢ V) := by
  let K := Icc ((x-1)/2) ((x+1)/2)
  have hKi : x ∈ interior K := by
    change x ∈ interior (Icc ((x-1)/2) ((x+1)/2))
    rw [interior_Icc]
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hK : K ⊆ Ioo (-1) 1 := by
    intro y hy
    change (x-1)/2 ≤ y ∧ y ≤ (x+1)/2 at hy
    exact ⟨by linarith [hy.1,hx.1],by linarith [hy.2,hx.2]⟩
  let S : Set (ℝ × ℝ) := Icc 0 (1/4) ×ˢ K
  have hDom : S ⊆ upperPolarDomain := by
    intro p hp
    exact ⟨⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩,hK hp.2⟩
  have hMap : MapsTo upperPolar S (closedBall (0:ℂ) 1) := fun _ hp =>
    (upperPolar_closed_disk_iff (hDom hp)).mpr hp.1.1
  have hG : ContDiffOn ℝ ∞ (f ∘ upperPolar) S :=
    hf.comp (upperPolar_contDiffOn.mono hDom) hMap
  obtain ⟨g,V,hV,hg,hEq⟩ := DifferentialGeometry.Analysis.borel_interval_extend_param
    (fun s y : ℝ => f (upperPolar (s,y))) (1/4) (by norm_num) K x hKi hG
  obtain ⟨O,hOV,hO,hxO⟩ :=
    _root_.mem_nhds_iff.mp (inter_mem hV (isOpen_Ioo.mem_nhds hx))
  exact ⟨Function.uncurry g,O,hO,hxO,hOV.trans inter_subset_right,
    hg.mono (Set.prod_mono_right (hOV.trans inter_subset_left)),
    fun _ hp => hEq _ hp.1 _ ((hOV hp.2).1)⟩

end Poincare4D.H1.Handle.I3C
