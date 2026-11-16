import PCEHalfSpaceID
import Mathlib.Topology.OpenPartialHomeomorph.Basic

noncomputable section
set_option autoImplicit false
open Set Topology
namespace Poincare4D.ParentCollarLead.PCE

/-- Localizing reflection invariance of domain in target half-space charts. -/
theorem isOpen_image_of_halfspace_charts
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Y : Type*} [TopologicalSpace Y]
    {U : Set (E × Ici (0 : ℝ))} (hU : IsOpen U)
    {f : E × Ici (0 : ℝ) → Y} (hf : ContinuousOn f U) (hinj : InjOn f U)
    (hcharts : ∀ x ∈ U,
      ∃ e : OpenPartialHomeomorph Y (E × Ici (0 : ℝ)),
        f x ∈ e.source ∧ ∀ z ∈ U, f z ∈ e.source →
          ((e (f z)).2.val = 0 ↔ z.2.val = 0)) :
    IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨x, hx, rfl⟩
  obtain ⟨e, he, hboundary⟩ := hcharts x hx
  let V := U ∩ f ⁻¹' e.source
  have hV : IsOpen V := hf.isOpen_inter_preimage hU e.open_source
  let g : E × Ici (0 : ℝ) → E × Ici (0 : ℝ) := e ∘ f
  have hgc : ContinuousOn g V :=
    e.continuousOn.comp (hf.mono inter_subset_left) (fun _ hz => hz.2)
  have hgi : InjOn g V := by
    intro z hz z' hz' heq
    exact hinj hz.1 hz'.1 (e.injOn hz.2 hz'.2 heq)
  have hgb : ∀ z ∈ V, (g z).2.val = 0 ↔ z.2.val = 0 :=
    fun z hz => hboundary z hz.1 hz.2
  have hgOpen : IsOpen (g '' V) :=
    isOpen_image_halfSpace_of_continuousOn_injOn_boundary_iff rfl hV hgc hgi hgb
  have htarget : g '' V ⊆ e.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_source hz.2
  have hopen : IsOpen (f '' V) := by
    have ht := e.isOpen_image_symm_of_subset_target hgOpen htarget
    have himage : e.symm '' (g '' V) = f '' V := by
      rw [image_image]
      apply image_congr
      intro z hz
      exact e.left_inv hz.2
    rwa [himage] at ht
  exact Filter.mem_of_superset (hopen.mem_nhds ⟨x, ⟨hx, he⟩, rfl⟩)
    (image_mono inter_subset_left)

end Poincare4D.ParentCollarLead.PCE
