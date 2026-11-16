import SBA5R4EndpointPin
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff
namespace Poincare4D.SBA5.R4
open ThreeStageSmoothAtlas SmoothStageLead ParentCollarLead
open GlobalSelfPlumbing (Ambient normalRadius)
variable {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {N : ℕ}

theorem endpoint_fullPort_record (P : ParentCollarR2 sign k N) (j : Bool) (q : Ambient)
    (hq : q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε) (hz : q.1.im = 0)
    (hx : jSide j*(q.1.re-jTau j) = P.η₀) :
    ∃ U : Set (SBase.Block sign), ∃ hU : IsOpen U, P.G q ∈ U ∧
      Nonempty (SBase.FullPortCoordinates sign (k,j) ((rawParentChart P q.1.re).restr U)) := by
  have hn := (endpoint_model_smooth_nearby P j q hq hz hx).and (endpoint_model_pinning_nearby P j q hq hz hx)
  obtain ⟨V,hsub,hV,hqV⟩ := mem_nhds_iff.mp hn
  exact fullPort_record_of_open_smooth_model P q hq (k,j) (endpointModel P j) V hV hqV
    (fun r hr => (hsub hr).1.contDiffWithinAt) (endpoint_model_derivative P j q hq hz hx)
    (fun r hr hmem => (hsub hr).2 hmem)

theorem common_endpoint (P : ParentCollarR2 sign k N) (τ : ℝ) (j : Bool) (q : Ambient)
    (hq : q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε) (hz : q.1.im = 0)
    (hx : jSide j*(q.1.re-jTau j) = P.η₀)
    (e : SBase.Chart sign) (he : R2.A1Shape sign e) : HasCommonBoundaryChart P τ e (P.G q) := by
  obtain ⟨U,hU,hxU,⟨A⟩⟩ := endpoint_fullPort_record P j q hq hz hx
  have hrep := (Filter.Eventually.self_of_nhds (endpoint_model_pinning_nearby P j q hq hz hx)) hq
  obtain ⟨p,hp,hpg⟩ := hrep
  let pr : cReg (k,j) := ⟨p.val,by
    refine ⟨?_,p.property.1,p.property.2⟩
    rw [hp]
    exact endpoint_model_base_gt P j q hq hz hx⟩
  have hrep' : SBase.FullPortRep sign (k,j) (endpointModel P j q) (cdisk sign (k,j) pr) := by
    rw [← hp]
    exact cdisk_fullPortRep (k,j) pr
  have hg : P.G q = cdisk sign (k,j) pr := fullPortRep_unique (k,j) ⟨p,hp,hpg⟩ hrep'
  have hb : cdisk sign (k,j) pr ∈ FiniteKinkBoundary.boundarySet sign := by
    rw [← hg]
    exact (P.boundary q ⟨hq.1,RevPC.parentPiece_im hq⟩).mpr hz
  have hn : ‖pr.val.2‖ = normalRadius := by
    apply le_antisymm pr.property.2.2
    by_contra h
    exact ((cdisk_interior_iff sign (k,j) pr).mpr (lt_of_not_ge h)) hb
  apply common_boundary_from_centered_phase P τ e q hq
  rw [hg]
  exact common_from_fullPort_record P q.1.re e he (k,j) pr hn U hU (hg ▸ hxU)
    (hg ▸ parent_center_source P q hq) A
end Poincare4D.SBA5.R4
