import SBA5R4CompatShapes
noncomputable section
set_option autoImplicit false
open Set
namespace Poincare4D.SBA5.R4
open SmoothStageLead ParentCollarLead
variable {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {N : ℕ}

theorem parent_center_source (P : ParentCollarR2 sign k N) (q : GlobalSelfPlumbing.Ambient)
    (hq : q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε) :
    P.G q ∈ (rawParentChart P q.1.re).source := by
  rw [rawParentChart_source]
  exact ⟨q,⟨hq,by simp [phaseWindow]⟩,rfl⟩

theorem common_from_model_neighborhood (P : ParentCollarR2 sign k N) (τ : ℝ)
    (c e : SBase.Chart sign) (x : SBase.Block sign) (hx : x ∈ (rawParentChart P τ).source)
    (hc : x ∈ c.source) (U : Set (SBase.Block sign)) (hU : IsOpen U) (hxU : x ∈ U)
    (hmodel : Compat ((rawParentChart P τ).restr U) c) (hce : Compat c e) : HasCommonBoundaryChart P τ e x := by
  let d := ((rawParentChart P τ).restr U).restr c.source
  refine ⟨d,?_,compat_restr_right (compat_restr_right (compat_self _) U hU) c.source c.open_source,?_⟩
  · change x ∈ (((rawParentChart P τ).restr U).restr c.source).source
    rw [OpenPartialHomeomorph.restr_source' _ _ c.open_source,OpenPartialHomeomorph.restr_source' _ _ hU]
    exact ⟨⟨hx,hxU⟩,hc⟩
  · apply compat_trans_of_source_subset (compat_restr_left hmodel c.source c.open_source) hce
    intro y hy
    rw [OpenPartialHomeomorph.restr_source' _ _ c.open_source] at hy
    exact hy.2
end Poincare4D.SBA5.R4
