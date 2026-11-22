import B7CylinderCharts

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped ContDiff Manifold
namespace Poincare4D.B7CylinderRim

open InteriorHalfSpace (E4)
open GlobalSelfPlumbing (Ambient)
open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage GeometricTower SmoothStage)
open SmoothStageLead B7Thinning B7RetainedScale B7IdentityScale

variable {Q : LevelTree}

/-- Smoothness of the identity on a named carrier, between the two
explicitly different atlas instances on the very same underlying Stage. -/
def SmoothCarrierIdentification (A B : SmoothStage Q 3) (i : CarrierLabel Q) : Prop :=
  @ContMDiffOn ℝ _ E4 _ _ H4 _ (𝓡∂ 4) (Stage Q 3) _ A.charts
    E4 _ _ H4 _ (𝓡∂ 4) (Stage Q 3) _ B.charts ∞ id (rootCarrierChart i).source

theorem smoothCarrierIdentification_of_literal (A B : SmoothStage Q 3) (i : CarrierLabel Q)
    (ha : HasCarrierParam A i) (hb : HasCarrierParam B i) :
    SmoothCarrierIdentification A B i := by
  obtain ⟨φ,hφ,φread⟩ := ha
  obtain ⟨ψ,hψ,ψread⟩ := hb
  let e := (letI := A.charts; φ.toPartialEquiv)
  let f := (letI := B.charts; ψ.toPartialEquiv)
  have he : e.source = ThreeStageSmoothAtlas.blockSrc i := hφ
  have hf : f.source = ThreeStageSmoothAtlas.blockSrc i := hψ
  have ht : e.target = (rootCarrierChart i).source := by
    rw [← e.image_source_eq_target,rootCarrierChart,canonChart_source]
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨⟨p,he ▸ hp⟩,(φread p (he ▸ hp)).symm⟩
    · rintro ⟨p,rfl⟩
      exact ⟨p.val,he.symm ▸ p.property,φread p.val p.property⟩
  have hm : MapsTo e.symm e.target f.source := by
    intro x hx
    rw [hf,← he]
    exact e.map_target hx
  have hφs := (letI := A.charts; φ.contMDiffOn_invFun)
  have hψs := (letI := B.charts; ψ.contMDiffOn_toFun)
  have h := @ContMDiffOn.comp ℝ _ E4 _ _ H4 _ (𝓡∂ 4) (Stage Q 3) _
    Ambient _ _ Ambient _ (𝓘(ℝ,Ambient)) Ambient _ E4 _ _ H4 _ (𝓡∂ 4) (Stage Q 3) _
    A.charts _ B.charts (⇑e.symm) e.target ∞ f.source (⇑f) hψs hφs hm
  unfold SmoothCarrierIdentification
  rw [← ht]
  have hx : EqOn (⇑f ∘ ⇑e.symm) id e.target := by
    intro x hx
    have hp : e.symm x ∈ ThreeStageSmoothAtlas.blockSrc i := he ▸ e.map_target hx
    have h₁ := ψread (e.symm x) hp
    have h₂ := φread (e.symm x) hp
    exact h₁.trans (h₂.symm.trans (e.right_inv hx))
  exact @ContMDiffOn.congr ℝ _ E4 _ _ H4 _ (𝓡∂ 4) (Stage Q 3) _ A.charts
    E4 _ _ H4 _ (𝓡∂ 4) (Stage Q 3) _ B.charts _ _ _ _ h hx.symm

theorem frozen_atlas_compares_on_carrier (G : GeometricTower Q 3) (i : CarrierLabel Q) :
    SmoothCarrierIdentification G.smoothStage (overlapAtlas Q) i ∧
      SmoothCarrierIdentification (overlapAtlas Q) G.smoothStage i := by
  obtain ⟨hg,ha⟩ := same_carrier_parametrization G i
  exact ⟨smoothCarrierIdentification_of_literal _ _ i hg ha,
    smoothCarrierIdentification_of_literal _ _ i ha hg⟩

end Poincare4D.B7CylinderRim
