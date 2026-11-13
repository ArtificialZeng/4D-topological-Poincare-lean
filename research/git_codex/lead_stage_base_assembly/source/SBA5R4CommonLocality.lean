import SBA5R4Terminal
noncomputable section
set_option autoImplicit false
open Set
open scoped Manifold ContDiff
namespace Poincare4D.SBA5.R4
open SmoothStageLead
variable {X : Type*} [TopologicalSpace X]

theorem compat_self (e : OpenPartialHomeomorph X H4) : Compat e e :=
  R3.compat_of_inverse_extension e e (Subset.refl _) (by intro u hu; rfl)

theorem compat_restr_right {e f : OpenPartialHomeomorph X H4} (h : Compat e f)
    (U : Set X) (hU : IsOpen U) : Compat e (f.restr U) := by
  have ho : IsOpen (e.target ∩ e.symm ⁻¹' U) := e.symm.continuousOn_toFun.isOpen_inter_preimage e.open_target hU
  have hm := closedUnderRestriction' (G := contDiffGroupoid ∞ (𝓡∂ 4)) h ho
  exact (contDiffGroupoid ∞ (𝓡∂ 4)).mem_of_eqOnSource hm
    (OpenPartialHomeomorph.symm_trans_restr f e hU)

theorem compat_restr_left {e f : OpenPartialHomeomorph X H4} (h : Compat e f)
    (U : Set X) (hU : IsOpen U) : Compat (e.restr U) f :=
  (compat_restr_right h.symm U hU).symm

theorem compat_trans_of_source_subset {e c f : OpenPartialHomeomorph X H4}
    (h : Compat e c) (h' : Compat c f) (hs : e.source ⊆ c.source) : Compat e f := by
  apply compat_of_local
  intro y hy
  rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source] at hy
  exact ⟨c,hs (e.map_target hy.1),h,h'⟩

theorem compat_iff_neighborhood_restriction (e f : OpenPartialHomeomorph X H4) :
    Compat e f ↔ ∀ x ∈ e.source, x ∈ f.source →
      ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Compat (e.restr U) f := by
  constructor
  · intro h x hx hf
    exact ⟨univ,isOpen_univ,mem_univ _,compat_restr_left h univ isOpen_univ⟩
  · intro h
    apply compat_of_local
    intro y hy
    rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source] at hy
    obtain ⟨U,hU,hx,hcomp⟩ := h (e.symm y) (e.map_target hy.1) hy.2
    refine ⟨e.restr U,?_,compat_restr_right (compat_self e) U hU,hcomp⟩
    rw [OpenPartialHomeomorph.restr_source' _ U hU]
    exact ⟨e.map_target hy.1,hx⟩

theorem common_boundary_iff_neighborhood {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {N : ℕ}
    (P : ParentCollarLead.ParentCollarR2 sign k N) (τ : ℝ) (e : SBase.Chart sign) (x : SBase.Block sign)
    (hx : x ∈ (rawParentChart P τ).source) : HasCommonBoundaryChart P τ e x ↔
      ∃ U : Set (SBase.Block sign), IsOpen U ∧ x ∈ U ∧ Compat ((rawParentChart P τ).restr U) e := by
  constructor
  · rintro ⟨c,hc,hpc,hce⟩
    refine ⟨c.source,c.open_source,hc,compat_trans_of_source_subset
      (compat_restr_left hpc c.source c.open_source) hce ?_⟩
    intro y hy
    rw [OpenPartialHomeomorph.restr_source' _ _ c.open_source] at hy
    exact hy.2
  · rintro ⟨U,hU,hxU,hcomp⟩
    refine ⟨(rawParentChart P τ).restr U,?_,compat_restr_right (compat_self _) U hU,hcomp⟩
    rw [OpenPartialHomeomorph.restr_source' _ _ hU]
    exact ⟨hx,hxU⟩
end Poincare4D.SBA5.R4
