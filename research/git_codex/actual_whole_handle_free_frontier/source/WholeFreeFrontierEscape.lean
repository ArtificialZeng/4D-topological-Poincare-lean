import ActualWholeFrontierCharts
import ActualOriginalBottomClockTrace

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualWholeHandleFreeFrontier
open NativeArcNormalLift NativeSmoothEndCollar

/-- A positive-clock path in a genuine open chart prevents ambient interior.
This is relative to the actual ambient topology, including its physical ends. -/
theorem frontier_of_chart_escape {X : Type*} [TopologicalSpace X]
    (φ : OpenPartialHomeomorph ArcEndParameters X) (A : Set X)
    (z : ArcEndParameters) (hz : z∈φ.source) (hm : φ z∈A)
    (p : C(I,ArcEndParameters)) (hp : p 0=z)
    (hout : ∀t : I,0<(t:ℝ) → p t∈φ.source → φ (p t)∉A) :
    φ z∈frontier A := by
  refine ⟨subset_closure hm,?_⟩
  intro hi
  let V := p ⁻¹' (φ.source∩φ ⁻¹' interior A)
  have hV : IsOpen V :=
    (φ.continuousOn.isOpen_inter_preimage φ.open_source isOpen_interior).preimage p.continuous
  have h0 : (0:I)∈V := by change p 0∈φ.source∩φ ⁻¹' interior A; rw [hp]; exact ⟨hz,hi⟩
  obtain ⟨a,b,hab,hs⟩ := hV.exists_Ioo_subset ⟨0,h0⟩
  obtain ⟨t,hat,htb⟩ := exists_between hab
  have ht := hs ⟨hat,htb⟩
  have htpos : 0<(t:ℝ) := lt_of_le_of_lt a.property.1 hat
  exact hout t htpos ht.1 (interior_subset ht.2)

/-- All closed whole labels move towards axial interior, outwards normally,
and towards a native clock strictly above the old roof. -/
def escapePath (z : ArcEndParameters) : C(I,ArcEndParameters) where
  toFun t := (((1-(t:ℝ))*z.1.1+(t:ℝ)/2,(1+(t:ℝ))•z.1.2),
    ⟨(1-(t:ℝ))*(z.2:ℝ)+(t:ℝ)*(3/4), by
      constructor
      · exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) z.2.property.1)
          (mul_nonneg t.property.1 (by norm_num))
      · nlinarith [t.property.1,t.property.2,z.2.property.1,z.2.property.2]⟩)
  continuous_toFun := by fun_prop

theorem escapePath_zero (z : ArcEndParameters) : escapePath z 0=z := by
  apply Prod.ext
  · apply Prod.ext <;> simp [escapePath]
  · apply Subtype.ext; simp [escapePath]

theorem escapePath_axis (z : ArcEndParameters) (hz : z.1.1∈Icc (0:ℝ) 1)
    (t : I) (ht : 0<(t:ℝ)) :
    0<(escapePath z t).1.1 ∧ (escapePath z t).1.1<1 := by
  change 0<(1-(t:ℝ))*z.1.1+(t:ℝ)/2 ∧
    (1-(t:ℝ))*z.1.1+(t:ℝ)/2<1
  constructor <;> nlinarith [t.property.2, hz.1,hz.2]

theorem escapePath_not_box (r : ℝ) (hr : 0<r) (z : ArcEndParameters)
    (hb : ‖z.1.2‖=r ∨ (z.2:ℝ)=1/2) (t : I) (ht : 0<(t:ℝ)) :
    ¬(‖(escapePath z t).1.2‖≤r ∧ ((escapePath z t).2:ℝ)≤1/2) := by
  intro h
  rcases hb with hn | hs
  · have hnorm : ‖(escapePath z t).1.2‖=(1+(t:ℝ))*r := by
      change ‖(1+(t:ℝ))•z.1.2‖=(1+(t:ℝ))*r
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith),hn]
    rw [hnorm] at h
    nlinarith [h.1]
  · have hc : ((escapePath z t).2:ℝ)=(1-(t:ℝ))*(z.2:ℝ)+(t:ℝ)*(3/4) := rfl
    rw [hc,hs] at h
    linarith [h.2]

/-- At a normal free face or roof, an actual local enlarged-tail reading
forces complement points arbitrarily near the given whole point. The reading
permits both old axial sides, so it applies at either foot as well as away
from the feet. It supplies no frontier certificate as an input. -/
theorem frontier_of_box_control {X : Type*} [TopologicalSpace X]
    (φ : OpenPartialHomeomorph ArcEndParameters X) (A : Set X)
    (r : ℝ) (hr : 0<r) (z : ArcEndParameters)
    (hz : z∈φ.source) (hm : φ z∈A)
    (haxis : z.1.1∈Icc (0:ℝ) 1)
    (hb : ‖z.1.2‖=r ∨ (z.2:ℝ)=1/2)
    (hread : ∀y∈φ.source,φ y∈A →
      y.1.1≤0 ∨ 1≤y.1.1 ∨ (‖y.1.2‖≤r ∧ (y.2:ℝ)≤1/2)) :
    φ z∈frontier A := by
  apply frontier_of_chart_escape φ A z hz hm (escapePath z) (escapePath_zero z)
  intro t ht hsource hmem
  have ha := escapePath_axis z haxis t ht
  rcases hread (escapePath z t) hsource hmem with hleft | hright | hbox
  · exact (not_le_of_gt ha.1) hleft
  · exact (not_le_of_gt ha.2) hright
  · exact escapePath_not_box r hr z hb t ht hbox

end Poincare4D.ActualWholeHandleFreeFrontier
