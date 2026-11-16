import SBA5R4Close
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
namespace Poincare4D.SBA5.R4
open SmoothStageLead ThreeStageSmoothAtlas ParentCollarLead
open GlobalSelfPlumbing (Ambient)
variable {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {N : ℕ}

theorem fullPort_record_of_local_data (P : ParentCollarR2 sign k N) (τ : ℝ)
    (a : FiniteKinkPorts.Label n) (V : Set Ambient) (hV : IsOpen V) (F Q : Ambient → Ambient)
    (hdata : ∀ r ∈ V, r ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε →
      SBase.FullPortRep sign a (F r) (P.G r) ∧ ContDiffAt ℝ ∞ F r ∧
      ContDiffAt ℝ ∞ Q (F r) ∧ Q (F r) = r) :
    ∃ U : Set (SBase.Block sign), ∃ hU : IsOpen U,
      (∀ q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε ∩ phaseWindow τ,
        q ∈ V → P.G q ∈ U) ∧
      Nonempty (SBase.FullPortCoordinates sign a ((rawParentChart P τ).restr U)) := by
  let e := rawParentChart P τ
  let W : Set H4 := {u | parentParamsE u.val ∈ V}
  have hW : IsOpen W := hV.preimage (contDiff_parentParamsE.continuous.comp continuous_subtype_val)
  let U := e.source ∩ e ⁻¹' W
  have hU : IsOpen U := e.isOpen_inter_preimage hW
  let c := e.restr U
  have info (x : SBase.Block sign) (hx : x ∈ c.source) :
      ∃ r, r ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε ∩ phaseWindow τ ∧
        r ∈ V ∧ P.G r = x ∧ (c x).val = parentCoords r := by
    rw [OpenPartialHomeomorph.restr_source' _ _ hU] at hx
    obtain ⟨r,hr,hrx⟩ := (rawParentChart_source P τ ▸ hx.1)
    have hv : parentParamsE (e x).val ∈ V := hx.2.2
    have hc : (c x).val = parentCoords r := by rw [← hrx]; exact rawParentChart_apply P τ r hr
    have hec : (e x).val = parentCoords r := hc
    rw [hec,parentParamsE_coords] at hv
    exact ⟨r,hr,hv,hrx,hc⟩
  have coord (p : SBase.fullPortSource a) (hp : SBase.fullPortMap sign a p ∈ c.source) :
      ∃ r, r ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε ∧ r ∈ V ∧
        p.val = F r ∧ (c (SBase.fullPortMap sign a p)).val = parentCoords r := by
    obtain ⟨r,hr,hv,hx,hc⟩ := info _ hp
    obtain ⟨p',hp',hm⟩ := (hdata r hv hr.1).1
    have heq : p' = p := SBase.fullPortMap_injective sign a (hm.symm.trans hx)
    exact ⟨r,hr.1,hv,heq ▸ hp',hc⟩
  refine ⟨U,hU,?_,?_⟩
  · intro q hq hqV
    refine ⟨rawParentChart_source P τ ▸ ⟨q,hq,rfl⟩,?_⟩
    change parentParamsE ((rawParentChart P τ) (P.G q)).val ∈ V
    rw [rawParentChart_apply P τ q hq]
    change parentParamsE (parentCoords q) ∈ V
    simpa only [parentParamsE_coords] using hqV
  · refine ⟨{
      F := fun y => F (parentParamsE y)
      G := fun z => parentCoords (Q z)
      inverse := ?_
      forward := ?_
      smooth_inverse := ?_
      smooth_forward := ?_ }⟩
    · intro u hu
      obtain ⟨r,hr,hv,hx,hc⟩ := info (c.symm u) (c.map_target hu)
      rw [c.right_inv hu] at hc
      change SBase.FullPortRep sign a (F (parentParamsE u.val)) (c.symm u)
      rw [hc,parentParamsE_coords,← hx]
      exact (hdata r hv hr.1).1
    · intro p hp
      obtain ⟨r,hr,hv,hpc,hc⟩ := coord p hp
      rw [hpc,(hdata r hv hr).2.2.2]
      exact hc
    · intro y hy hyR
      obtain ⟨r,hr,hv,_,hc⟩ := info _ (c.map_target hy)
      rw [c.right_inv hy] at hc
      have hyv : ((𝓡∂ 4).symm y).val = y := (𝓡∂ 4).right_inv hyR
      rw [hyv] at hc
      have hpr : parentParamsE y = r := by rw [hc,parentParamsE_coords]
      have hs := (hdata r hv hr.1).2.1
      rw [← hpr] at hs
      exact hs.comp y contDiff_parentParamsE.contDiffAt
    · intro p hp
      obtain ⟨r,hr,hv,hpc,_⟩ := coord p hp
      rw [hpc]
      exact contDiff_parentCoords.contDiffAt.comp _ (hdata r hv hr).2.2.1
end Poincare4D.SBA5.R4
