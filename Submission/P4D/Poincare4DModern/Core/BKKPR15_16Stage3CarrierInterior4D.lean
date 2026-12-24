import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3SelectedMixedWhitneyFamily4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3LocalMoves4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The compact carrier chosen for a Whitney disc contains an ambient
open neighborhood of its full core, not merely a closed image of it.
This supplies the open support neighborhood required by Fig. 15.9
while keeping every edit in the preselected compact control envelopes. -/

set_option autoImplicit false

noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]

/-- A smooth immersion of an open four-dimensional domain with regular
full differential has open image even when it is globally noninjective. -/
theorem stage3_isOpen_image_of_regular_map
    {U : Set Euc4} (hU : IsOpen U) {f : Euc4 → M}
    (hsm : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ f U)
    (hreg : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (f z) ∘ f) z)) :
    IsOpen (f '' U) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨V,hV,hzV,hVU,hVinj⟩ :=
    exists_open_nhds_injOn_of_bij_fderiv_4d hU hsm hz (hreg z hz)
  obtain ⟨_,hImg,_,_,_,_⟩ := exists_smooth_inverse_of_injOn_immersion hV (hsm.mono hVU)
    (fun x hx => hreg x (hVU hx)) hVinj
  exact Filter.mem_of_superset (hImg.mem_nhds ⟨z,hzV,rfl⟩) (Set.image_mono hVU)

variable {r : M → HalfLine} {δW : ControlRadius} {K_fill : Set M}
  {ρ : ℝ} {Φ : Euc4 → M}
  (W : FramedWhitneyDiscOnCollar4D r δW K_fill ρ Φ)

/-- The half-thickening of the actual Whitney lens has open image,
by its full normal framing regularity. -/
theorem FramedWhitneyDiscOnCollar4D.isOpen_halfThickeningImage :
    IsOpen (W.Ψ_W '' Metric.thickening (W.r_W / 2) parabLens4D) := by
  have hsub := Metric.thickening_mono (half_le_self W.hrW_pos.le) parabLens4D
  exact stage3_isOpen_image_of_regular_map Metric.isOpen_thickening
    (W.contMDiffOn_Ψ.mono hsub) (fun z hz => W.bij_fderiv_Ψ z (hsub hz))

/-- All core points are inside the interior of the fixed compact Whitney
carrier, including those on both boundary arcs. Local finger/Whitney
moves may use this interior as the open support neighborhood. -/
theorem FramedWhitneyDiscOnCollar4D.image_lens_subset_interior_compactCarrier :
    W.Ψ_W '' parabLens4D ⊆ interior W.compactCarrier := by
  refine (Set.image_mono (Metric.self_subset_thickening (half_pos W.hrW_pos) _)).trans ?_
  exact interior_maximal (Set.image_mono (Metric.thickening_subset_cthickening _ _))
    W.isOpen_halfThickeningImage

theorem FramedWhitneyDiscOnCollar4D.core_mem_interior_compactCarrier
    (p : Euc 2) (hp : p ∈ parabLens2D) :
    W.wCore p ∈ interior W.compactCarrier := by
  exact W.image_lens_subset_interior_compactCarrier
    ⟨WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0],⟨rfl,rfl,hp⟩,rfl⟩

#print axioms stage3_isOpen_image_of_regular_map
#print axioms FramedWhitneyDiscOnCollar4D.core_mem_interior_compactCarrier

end Poincare4DModern.Core
