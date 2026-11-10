import WhiteheadSpanningDiskFlat
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology Filter
open Poincare4D.BingShrinking.Whitehead

abbrev Strip := ℝ × (ℝ × ℂ)

def stripMap (H : ℝ × ℝ → ℝ) : Strip → Ambient := angleCover ∘ flatShear H

theorem local_angleCover : IsLocalHomeomorph angleCover := by
  intro x
  have hco : IsLocalHomeomorph (fun r : ℝ => (r : Real.Angle)) :=
    AddCircle.isLocalHomeomorph_coe (2 * Real.pi)
  obtain ⟨e, hx, he⟩ := hco x.1
  refine ⟨e.prod (OpenPartialHomeomorph.refl (ℝ × ℂ)), ⟨hx, mem_univ _⟩, ?_⟩
  funext p
  change ((p.1 : Real.Angle), p.2) = (e p.1, p.2)
  rw [← he]

theorem local_stripMap {H : ℝ × ℝ → ℝ} (hH : Continuous H) : IsLocalHomeomorph (stripMap H) :=
  local_angleCover.comp (flatShearHomeo hH).isLocalHomeomorph

/-- A compact injective lift of hole and disk suffices for the ambient open chart.
This avoids explicit estimates on all pairs in an open thickening. -/
theorem exists_strip_neighbourhood {H : ℝ × ℝ → ℝ} (hH : Continuous H)
    {K : Set Strip} (hK : IsCompact K) (hi : InjOn (stripMap H) K) :
    ∃ V : Set Strip, IsOpen V ∧ K ⊆ V ∧
      Topology.IsOpenEmbedding (V.domRestrict (stripMap H)) ∧ IsOpen (stripMap H '' V) := by
  have hl := local_stripMap hH
  obtain ⟨V, hV, hKV, hinj⟩ := hi.exists_isOpen_superset hK
    (fun x _ => hl.continuous.continuousAt)
    (fun x _ => by
      obtain ⟨U, hU, hx, hUi⟩ := hl.isLocallyInjective x
      exact ⟨U, hU.mem_nhds hx, hUi⟩)
  refine ⟨V, hV, hKV, ?_, hl.isOpenMap V hV⟩
  exact Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hl.continuous.comp continuous_subtype_val) hinj.injective
    (hl.isOpenMap.comp hV.isOpenEmbedding_subtypeVal.isOpenMap)

end Poincare4D.IdealDesign.HoleParam
