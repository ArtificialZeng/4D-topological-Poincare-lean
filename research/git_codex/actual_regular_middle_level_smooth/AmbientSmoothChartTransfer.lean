import AmbientSmoothLevelAtlas
import LevelRestriction

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRegularMiddleLevelSmooth
open NativeLevelRestriction

variable {E F H K X Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace Y] [ChartedSpace K Y]

/-- Transfer certified chart data through a REAL original partial
diffeomorphism. The level restriction is exactly the existing anchored
OPH helper; smooth formulas are composed, not assumed as compatibility. -/
def transferAmbientSmoothLevelChart
    (e : PartialDiffeomorph I J X Y ∞) (f : X → ℝ) (g : Y → ℝ) (c : ℝ)
    (h : ∀ x∈e.source, g (e x)=f x) (x₀ : X) (hx₀ : x₀∈e.source) (hc₀ : f x₀=c)
    (BdX : X → Prop) (BdY : Y → Prop)
    (C : AmbientSmoothLevelChart I (fun x => f x=c) BdX ⟨x₀,hc₀⟩)
    (hboundary : BdX x₀ ↔ BdY (e x₀)) :
    AmbientSmoothLevelChart J (fun y => g y=c) BdY ⟨e x₀,(h x₀ hx₀).trans hc₀⟩ := by
  let L := levelRestriction e.toOpenPartialHomeomorph f g c h x₀ hx₀ hc₀
  let q₀ : {x : X // f x=c} := ⟨x₀,hc₀⟩
  let w₀ : {y : Y // g y=c} := ⟨e x₀,(h x₀ hx₀).trans hc₀⟩
  have hL₀ : L q₀=w₀ := Subtype.ext
    (levelRestriction_apply_val e.toOpenPartialHomeomorph f g c h x₀ hx₀ hc₀ q₀ hx₀)
  have hw₀ : w₀∈L.target := by rw [← hL₀]; exact L.map_source hx₀
  have hinv₀ : L.symm w₀=q₀ := by rw [← hL₀]; exact L.left_inv hx₀
  let E := L.symm.trans C.chart
  refine {
    chart := E
    center_mem := ⟨hw₀,by change L.symm w₀∈C.chart.source; rw [hinv₀]; exact C.center_mem⟩
    domain := e.target ∩ e.symm ⁻¹' C.domain
    forward := C.forward ∘ e.symm
    forward_smooth := C.forward_smooth.comp (e.symm.contMDiffOn.mono inter_subset_left)
      (fun _ hy => hy.2)
    source_domain := ?_
    forward_eq := ?_
    inverse_smooth := ?_
    boundary_at_center := ?_ }
  · intro w hw
    refine ⟨hw.1,?_⟩
    have hval := levelRestriction_symm_apply_val e.toOpenPartialHomeomorph f g c h x₀ hx₀ hc₀ w hw.1
    change (L.symm w).val=e.symm w.val at hval
    change e.symm w.val∈C.domain
    rw [← hval]
    exact C.source_domain (L.symm w) hw.2
  · intro w hw
    have hval := levelRestriction_symm_apply_val e.toOpenPartialHomeomorph f g c h x₀ hx₀ hc₀ w hw.1
    change (L.symm w).val=e.symm w.val at hval
    change C.forward (e.symm w.val)=C.chart (L.symm w)
    rw [← hval]
    exact C.forward_eq (L.symm w) hw.2
  · have hCinv : ContMDiffOn (𝓡∂ 4) I ∞ (fun u => (C.chart.symm u).val) E.target :=
      C.inverse_smooth.mono inter_subset_left
    have hcomp := e.contMDiffOn.comp hCinv (fun u hu => hu.2)
    apply hcomp.congr
    intro u hu
    change (L (C.chart.symm u)).val=e (C.chart.symm u).val
    exact levelRestriction_apply_val e.toOpenPartialHomeomorph f g c h x₀ hx₀ hc₀
      (C.chart.symm u) hu.2
  · change (C.chart (L.symm w₀)).val 0=0 ↔ BdY (e x₀)
    rw [hinv₀]
    exact C.boundary_at_center.trans hboundary

end Poincare4D.ActualRegularMiddleLevelSmooth
