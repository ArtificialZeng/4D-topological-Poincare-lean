import PuncturedGluing
import IdealHandleSanity

noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealHandleModel
open Set Metric Topology

theorem annularCollarGluing_holds : annularCollarGluingTarget := by
  intro Y _ q hproper hquot y₀ hf hV hsat _ _ hinj happ
  have hU : IsOpen annularImage :=
    (isOpen_lt ((continuous_fst.comp continuous_subtype_val).norm) continuous_const).inter
      (isOpen_lt continuous_const ((continuous_snd.comp continuous_subtype_val).norm))
  have hUC : Disjoint annularImage typeIII := by
    rw [← chart_range]
    exact typeIII_disjoint_chart.symm
  have hsingle : ∀ x : Handle, x ∉ typeIII → x ∉ annularImage →
      ∀ z : Handle, q z = q x → z = x := by
    intro x hxC hxU z hzx
    have hzC : z ∉ typeIII := by
      intro hzC
      apply hxC
      rw [← hf] at hzC ⊢
      change q x = y₀
      exact hzx.symm.trans hzC
    have hzU : z ∉ annularImage := by
      intro hzU
      apply hxU
      rw [← hsat]
      exact ⟨z,hzU,hzx⟩
    have hxcol : x ∈ collarRegion := by
      rcases handle_cover x with (h | h) | h
      · exact (hxU (chart_range ▸ h)).elim
      · exact (hxC h).elim
      · exact h
    have hzcol : z ∈ collarRegion := by
      rcases handle_cover z with (h | h) | h
      · exact (hzU (chart_range ▸ h)).elim
      · exact (hzC h).elim
      · exact h
    exact congrArg (fun u : ↥collarRegion => (u : Handle))
      (hinj (Subtype.ext (show q z = q x from hzx) : imageRestriction q collarRegion ⟨z,hzcol⟩ =
        imageRestriction q collarRegion ⟨x,hxcol⟩))
  exact punctured_gluing q hproper.continuous hproper.isClosedMap hquot.surjective
    typeIII annularImage protectedCollar y₀ hf typeIII_nonempty hUC hU hV hsat hsingle happ
end Poincare4D.IdealHandleModel
